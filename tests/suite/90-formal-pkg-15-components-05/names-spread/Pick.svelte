<script>
	let { children = $bindable(), row } = $props();
</script><i>{typeof children === 'string' ? children : 'content'}, {typeof row === 'string' ? row : 'content'}</i>