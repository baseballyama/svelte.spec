<script>
	let { value = $bindable() } = $props();
	value ??= 'from child';
</script>

<p>{value}</p>
