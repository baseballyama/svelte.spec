<script>
	const value = await Promise.resolve('ready');
	let doubled = $derived(await Promise.resolve(value + value));
</script>

<p>{value} {doubled}</p>
