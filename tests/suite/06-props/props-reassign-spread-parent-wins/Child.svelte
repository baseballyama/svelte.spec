<script>
	let { options = $bindable(String('foo')) } = $props();

	options = 'bar';
</script>

<p>{options}</p>
