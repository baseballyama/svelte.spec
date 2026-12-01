<script>
	let { children, ...props } = $props();
</script>

<span class="inner" {...props}>{@render children?.()}</span>
