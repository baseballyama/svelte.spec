<svelte:options customElement={{ tag: 'ce-t-config-scope-shadow-derived', shadow: { mode } }} />

<script module>
	const mode = $derived('closed');
</script>

<p>derived</p>
