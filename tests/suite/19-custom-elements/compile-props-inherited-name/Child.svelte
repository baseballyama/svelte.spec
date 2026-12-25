<svelte:options customElement="ce-t-props-inherited-name" />

<script>
	let { a, toString } = $props();
</script>

<p>{a}{toString}</p>
