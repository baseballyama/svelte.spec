<svelte:options customElement="ce-t-prop-set-before" />

<script>
	let { items = [], label = 'fallback' } = $props();
</script>

<p>{label}: {items.join(',')}</p>
