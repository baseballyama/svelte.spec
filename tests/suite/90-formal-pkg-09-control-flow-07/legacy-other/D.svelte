<script>
	let { value, s, x, y } = $props();
	const initial = value;
	console.log('init D ' + initial);
	$effect.pre(() => {
		console.log(`run preD ${initial} ${x}`);
		return () => console.log(`off preD ${initial}`);
	});
	$effect(() => {
		console.log(`run effD ${initial} ${y}`);
		return () => console.log(`off effD ${initial}`);
	});
</script>

<em title={y}>{initial}</em>
