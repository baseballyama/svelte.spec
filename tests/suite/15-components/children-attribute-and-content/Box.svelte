<script>
	let { children } = $props();
</script>

<div>{typeof children}{@render children?.()}{@render children?.()}</div>
