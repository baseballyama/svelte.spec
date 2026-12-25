<script>
	let { value = $bindable() } = $props();
</script>

<option {value}>{value}</option>
