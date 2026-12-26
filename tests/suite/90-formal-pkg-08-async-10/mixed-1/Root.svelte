<script>
	let { q } = $props();
</script>

<u title="{await q('v1')}">{await q('v2')} y</u><svelte:boundary><i title="{await q('v3')}">{await q('v4')} y</i>{#snippet pending()}<em>wait</em>{/snippet}</svelte:boundary><svelte:boundary><span title="{await q('v5')}">{await q('v6')} y</span>{#key await q('v7')}<span><span>static</span></span>{#if await q('v8')}<i title="{await q('v9')}">{await q('v10')} y</i><s>static</s>{/if}{/key}{#snippet pending()}<em>wait</em>{/snippet}</svelte:boundary><u>static</u>
