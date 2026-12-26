<script>
	let { q } = $props();
</script>

{#if await q('v1')}no{:else}<s>static</s>{/if}<svelte:boundary><svelte:boundary>{#key await q('v2')}{#if await q('v3')}<u>static</u>{/if}{/key}{#snippet pending()}<em>wait</em>{/snippet}</svelte:boundary>{#snippet pending()}<em>wait</em>{/snippet}</svelte:boundary>{#if await q('v4')}<svelte:boundary>{#key await q('v5')}{#if await q('v6')}no{:else}<i>static</i>{/if}{/key}{#snippet pending()}<em>wait</em>{/snippet}</svelte:boundary>{/if}
