<script>
	const value = await Promise.reject(new Error('script'));
</script>

<p>{value}</p>
