<svelte:options customElement={null} />

<script>
	let { name = 'world' } = $props();
</script>

<p>hello {name}</p>
