<script>
	let { value, x, y, b } = $props();
	const initial = value;
	console.log('init C2 ' + initial);
	$effect.pre(() => {
		console.log(`run p2 ${initial} ${(x && y)}`);
		return () => console.log(`off p2 ${initial}`);
	});
	$effect(() => {
		console.log(`run e2 ${initial} ${b}`);
		return () => console.log(`off e2 ${initial}`);
	});
</script>

<em>{b}</em>
