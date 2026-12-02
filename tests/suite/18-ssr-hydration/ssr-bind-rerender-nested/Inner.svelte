<script>
	let { value = $bindable() } = $props();
	if (value === undefined) value = 'inner';
</script>

<b>{value}</b>
