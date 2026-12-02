<svelte:options customElement={{ tag: 'ce-t-option-alone-object', shadow: 'none' }} />

<script>
	let { name = 'world' } = $props();
</script>

<p>hello {name}</p>
