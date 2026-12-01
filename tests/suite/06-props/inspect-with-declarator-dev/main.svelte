<script>
	let count = $state(0);
	const result = $inspect(count).with((type, value) => console.log(type, value));
</script>

<p>{String(result)}</p>
