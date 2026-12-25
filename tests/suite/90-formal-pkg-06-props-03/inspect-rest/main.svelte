<script>
	let { ...v } = $props();
	$inspect(v);
	$inspect(1, { x: [v] });
	$inspect(v).with(console.log);
	$inspect(1, v ? 1 : 2).with(() => {});
</script>
