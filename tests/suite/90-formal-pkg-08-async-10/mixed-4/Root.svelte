<script>
	let { q } = $props();
</script>

<i title="{await q('v1')}">{await q('v2')} y</i><svelte:boundary><svelte:boundary><i title="{await q('v3')}">{await q('v4')} y</i><span><svelte:boundary><b>static</b><b>static</b>{#snippet pending()}<em>wait</em>{/snippet}</svelte:boundary>{#if await q('v5')}no{:else}<b>static</b>{/if}</span>{#snippet pending()}<em>wait</em>{/snippet}</svelte:boundary>{#snippet pending()}<em>wait</em>{/snippet}</svelte:boundary><s>static</s><i>static</i>
