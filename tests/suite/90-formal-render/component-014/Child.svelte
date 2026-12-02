<script>
	let { x, y = 'dflt', children, row } = $props();
</script>

<span data-x={x}>{y}</span>{@render children?.()}{#if x > 3}{@render row?.(x)}{/if}
