<script>
	let { q } = $props();
</script>

<b>{await q('n')}</b>{await q('e')}<i>{await q('e')}</i>{#if await q('c')}{await q('n')}<u>{await q('x')}</u>{/if}{await q('n')}
