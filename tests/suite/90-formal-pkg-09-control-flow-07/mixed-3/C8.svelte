<script>
	let { value, x, a, b, c } = $props();
	const initial = value;
	console.log('init C8 ' + initial);
	$effect.pre(() => {
		console.log(`run p8 ${initial} ${(a || b)}`);
		return () => console.log(`off p8 ${initial}`);
	});
	$effect(() => {
		console.log(`run e8 ${initial} ${(b || x)}`);
		return () => console.log(`off e8 ${initial}`);
	});
</script>

<em>{x}</em>
