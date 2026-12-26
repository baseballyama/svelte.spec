<script>
	let { q } = $props();
</script>

<b>{await q('o')}</b><svelte:boundary><u title="{await q('t')}">{await q('x')}</u> {await q('y')}{#snippet pending()}<i>wait</i> ...{/snippet}</svelte:boundary><b>after</b>
