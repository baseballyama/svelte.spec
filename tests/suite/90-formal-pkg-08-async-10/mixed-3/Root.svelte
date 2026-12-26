<script>
	let { q } = $props();
</script>

<span title="{await q('v1')}">{await q('v2')} y</span><svelte:boundary>{#if await q('v3')}no{:else}<b><span>static</span></b><svelte:boundary><svelte:boundary><u>static</u><i>static</i>{#snippet pending()}<em>wait</em>{/snippet}</svelte:boundary>{#snippet pending()}<em>wait</em>{/snippet}</svelte:boundary>{/if}{#snippet pending()}<em>wait</em>{/snippet}</svelte:boundary>{#key await q('v4')}<svelte:boundary>{#if await q('v5')}no{:else}{#key await q('v6')}<u>static</u>{/key}<i><i>static</i><i>static</i></i>{/if}{#snippet pending()}<em>wait</em>{/snippet}</svelte:boundary>{/key}
