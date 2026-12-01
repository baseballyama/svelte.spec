<svelte:options customElement="ce-t-attr-change" />

<script>
	let { name = 'fallback' } = $props();
</script>

<p>{String(name)}</p>
