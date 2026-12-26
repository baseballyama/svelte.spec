<script>
	let { q } = $props();
</script>

<svelte:boundary><b>{await q('x')}</b><svelte:boundary><u>{await q('y')}</u>{#snippet pending()}<s>{await q('p')}</s>{/snippet}</svelte:boundary><svelte:boundary><u>{await q('z')}</u>{#snippet pending()}two{/snippet}</svelte:boundary>{#snippet pending()}<i>outer</i>{/snippet}</svelte:boundary><b>end</b>
