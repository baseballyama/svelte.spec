<script>
	let { label = 'default', ...rest } = $props();
</script>

<p>{Object.keys(rest).length} {label}</p>
