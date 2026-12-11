FROM python:3.11-slim
WORKDIR /opt/rezko
COPY requirements.txt .
RUN pip install --no-cache-dir -r requirements.txt
COPY main.py .
ENV PYTHONUNBUFFERED=1
CMD ["python", "/opt/rezko/main.py"]
