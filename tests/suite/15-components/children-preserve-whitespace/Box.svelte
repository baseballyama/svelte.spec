<script>
	let { children, other } = $props();
</script>

<p>{children ? 'children' : 'none'}</p>{@render other()}
