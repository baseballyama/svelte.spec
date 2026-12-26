<script>
	let { q } = $props();
</script>

<svelte:boundary><u>{await q('x')}</u>{#snippet pending()}<i>{await q('s')}</i>{#if await q('c')}<i>shown</i>{/if}{/snippet}</svelte:boundary><b>{await q('o')}</b>
