<script>
	let { a, ...rest } = $props();
</script>

<p>{a} {Object.keys(rest).join(',')}</p>
