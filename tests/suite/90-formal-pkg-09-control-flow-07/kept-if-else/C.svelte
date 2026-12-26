<script>
	let { value, x, y } = $props();
	const initial = value;
	console.log('init C ' + initial);
	$effect.pre(() => {
		console.log(`run preC ${initial} ${x}`);
		return () => console.log(`off preC ${initial}`);
	});
	$effect(() => {
		console.log(`run effC ${initial} ${y}`);
		return () => console.log(`off effC ${initial}`);
	});
</script>

<em title={y}>{initial}</em>
