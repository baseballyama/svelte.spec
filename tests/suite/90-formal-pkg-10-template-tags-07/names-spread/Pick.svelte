<script>
	let { children = $bindable(), row = $bindable() } = $props();
</script><i>{typeof children === 'string' ? 'start tag' : typeof children}, {typeof row === 'string' ? 'start tag' : typeof row}</i>