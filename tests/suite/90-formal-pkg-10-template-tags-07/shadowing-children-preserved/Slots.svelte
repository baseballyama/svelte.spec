<script>
	let { children, row, head } = $props();
</script><div>head[{@render head?.()}] row[{@render row?.(1, 'x')}{@render row?.(2, 'y')}] children[{@render children?.()}]</div>