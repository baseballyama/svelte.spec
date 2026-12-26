<script>
	let { q } = $props();
</script>

<p title="{await q('t')}">{await q('t')}</p>{@html await q('h')}<svelte:element this={await q('d')}><i>{await q('x')}</i>{@html await q('h2')}</svelte:element>{await q('x')}
