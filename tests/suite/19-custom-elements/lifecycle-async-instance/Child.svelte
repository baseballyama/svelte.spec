<svelte:options customElement="ce-t-async-instance" />

<script>
	let { name = 'world' } = $props();
	const greeting = await Promise.resolve('hello');
</script>

<p>{greeting} {name}</p>
