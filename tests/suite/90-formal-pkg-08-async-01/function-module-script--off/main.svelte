<script module>
	const p = await Promise.resolve(1);
	if (p) {
		await p;
	}
</script>

<p>{p}</p>
