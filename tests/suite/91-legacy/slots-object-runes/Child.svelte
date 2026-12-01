<script>
	let { children } = $props();
</script>

<p>{Object.keys($$slots).sort().join(',')}</p>
