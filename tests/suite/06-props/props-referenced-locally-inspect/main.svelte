<script>
	let { a, ...rest } = $props();

	$inspect(a, rest);
	$inspect(a).with(console.log);
</script>
