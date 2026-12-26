<script>
	let { value, x, y } = $props();
	const initial = value;
	console.log('init E ' + initial);
	$effect.pre(() => {
		console.log(`run preE ${initial} ${x}`);
		return () => console.log(`off preE ${initial}`);
	});
	$effect(() => {
		console.log(`run effE ${initial} ${y}`);
		return () => console.log(`off effE ${initial}`);
	});
</script>

<em title={y}>{initial}</em>
