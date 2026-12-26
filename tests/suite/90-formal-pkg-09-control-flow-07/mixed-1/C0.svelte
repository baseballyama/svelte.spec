<script>
	let { value, x, a, b, c } = $props();
	const initial = value;
	console.log('init C0 ' + initial);
	$effect.pre(() => {
		console.log(`run p0 ${initial} ${(b || b)}`);
		return () => console.log(`off p0 ${initial}`);
	});
	$effect(() => {
		console.log(`run e0 ${initial} ${a}`);
		return () => console.log(`off e0 ${initial}`);
	});
	$effect(() => {
		console.log(`run g0 ${initial} ${a}`);
		return () => console.log(`off g0 ${initial}`);
	});
</script>

<u>{(b || x)}</u>
