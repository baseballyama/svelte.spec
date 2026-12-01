<script>
	let { value = $bindable() } = $props();
	if (value === undefined) value = 'set by child';
</script>

<span>{value}</span>
