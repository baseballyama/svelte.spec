<script>
	let { n = 1, a = 'a of Self', children, row } = $props();
</script>{#if n > 0}<svelte:self n={n - 1}><!-- c -->{#snippet children()}block{/snippet}{#snippet row(i)}{i}{/snippet}</svelte:self>{:else}row[{@render row?.(1, n)}] children[{@render children?.()}]{/if}