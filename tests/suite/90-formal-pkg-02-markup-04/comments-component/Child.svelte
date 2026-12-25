<script>
	let { children, ...props } = $props();
</script>

<b data-child="" {...props}>{@render children?.()}</b>
