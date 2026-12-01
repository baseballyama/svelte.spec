<script>
	let { header } = $props();
</script>

<div>{typeof header === 'function' ? 'snippet' : header}</div>
