<script>
	let { depth, v } = $props();
</script>
<b style="color: var(--c, blue)">{depth}</b>{#if depth}<svelte:self depth={depth === 2 ? 1 : 0} v={v} --c={depth === 2 ? v : null} --d={depth} />{/if}
