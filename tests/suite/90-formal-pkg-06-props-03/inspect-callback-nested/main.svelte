<script>
	let { a, b } = $props();
	$inspect(1).with(a ? b : () => [a, b]);
</script>
