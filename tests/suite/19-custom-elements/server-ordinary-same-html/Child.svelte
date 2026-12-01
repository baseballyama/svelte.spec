<svelte:options customElement="ce-t-server-ordinary" />

<script>
	let { name = 'world' } = $props();
</script>

<p>hello {name}</p>
<slot><i>fallback</i></slot>
