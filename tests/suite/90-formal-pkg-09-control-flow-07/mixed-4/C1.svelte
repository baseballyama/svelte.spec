<script>
	let { value, x, y, a, b, c } = $props();
	const initial = value;
	console.log('init C1 ' + initial);
	$effect.pre(() => {
		console.log(`run p1 ${initial} ${(y || c)}`);
		return () => console.log(`off p1 ${initial}`);
	});
	$effect(() => {
		console.log(`run e1 ${initial} ${(x && b)}`);
		return () => console.log(`off e1 ${initial}`);
	});
	$effect(() => {
		console.log(`run g1 ${initial} ${a}`);
		return () => console.log(`off g1 ${initial}`);
	});
</script>

<i title={b}>{(a && a)}</i><b title={c}>{(y && c)}</b>
