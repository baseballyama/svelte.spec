<script>
	let { children } = $props();
</script>

<p>{typeof children === 'string' ? children : typeof children}</p>
