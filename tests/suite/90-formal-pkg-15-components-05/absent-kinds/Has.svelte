<script>
	let { n, children } = $props();
</script><i>{n}: {children === undefined ? 'none' : 'passed'}</i>