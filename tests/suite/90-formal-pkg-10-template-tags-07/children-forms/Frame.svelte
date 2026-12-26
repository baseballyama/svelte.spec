<script>
	let { children, a = 'a of the child', row } = $props();
</script><p>{a}</p>before {@render children()} between <u>{@render children()}</u>{@render row?.()} after