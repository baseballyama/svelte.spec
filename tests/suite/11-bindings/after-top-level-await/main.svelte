<script>
	await Promise.resolve();

	let ref = $state(null);
	let value = $state('value');

	$effect(() => console.log(!!ref, value));
</script>

<div bind:this={ref}>{!!ref}</div>
<input bind:value />
<input bind:value={() => value, (v) => (value = v)} />
