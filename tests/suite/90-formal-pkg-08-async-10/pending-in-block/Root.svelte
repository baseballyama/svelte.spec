<script>
	let { q } = $props();
</script>

{#if await q('c')}<b>{await q('x')}</b><svelte:boundary><u>{await q('y')}</u>{#snippet pending()}<i>wait</i>{/snippet}</svelte:boundary><b>end</b>{/if}<svelte:boundary>{await q('z')}{#snippet pending()}<i>other</i>{/snippet}</svelte:boundary>
