<svelte:options customElement="ce-t-attr-change" />

<script>
	let { name = 'fallback' } = $props();
</script>

<p>{name}</p>
