<script>
	let { value, x, y } = $props();
	const initial = value;
	console.log('init B ' + initial);
	$effect.pre(() => {
		console.log(`run preB ${initial} ${x}`);
		return () => console.log(`off preB ${initial}`);
	});
	$effect(() => {
		console.log(`run effB ${initial} ${y}`);
		return () => console.log(`off effB ${initial}`);
	});
</script>

<em title={y}>{initial}</em>
