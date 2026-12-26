<script>
	let { q } = $props();
</script>

{#if await q('v1')}no{:else}{#if await q('v2')}{#if await q('v3')}no{:else}{#if await q('v4')}no{:else}<u>static</u><u>static</u>{/if}{#if await q('v5')}<span>static</span><s>static</s>{/if}{/if}{/if}{/if}<svelte:boundary>{#if await q('v6')}<i title="{await q('v7')}">{await q('v8')} y</i>{/if}<i>static</i>{#snippet pending()}<em>wait</em>{/snippet}</svelte:boundary>{#if await q('v9')}{#key await q('v10')}<u>static</u><span>static</span>{/key}<u>static</u>{/if}
