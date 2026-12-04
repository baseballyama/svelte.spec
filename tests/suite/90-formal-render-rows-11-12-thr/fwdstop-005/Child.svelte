<script>
	let { children, ...rest } = $props();
</script>

<span {...rest} data-el>{@render children()}</span>
