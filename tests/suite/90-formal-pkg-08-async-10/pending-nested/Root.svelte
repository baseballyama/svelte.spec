<script>
	let { q } = $props();
</script>

<svelte:boundary><b>{await q('x')}</b><svelte:boundary><u>{await q('y')}</u>{#snippet pending()}<i>inner</i>{/snippet}</svelte:boundary>{#snippet pending()}<i>outer</i><svelte:boundary><s>{await q('p')}</s>{#snippet pending()}<s>in snippet</s>{/snippet}</svelte:boundary>{/snippet}</svelte:boundary>
