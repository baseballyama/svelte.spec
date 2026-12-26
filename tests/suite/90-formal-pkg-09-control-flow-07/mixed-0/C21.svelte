<script>
	let { value, x, y, a, c } = $props();
	const initial = value;
	console.log('init C21 ' + initial);
	$effect.pre(() => {
		console.log(`run p21 ${initial} ${(c || x)}`);
		return () => console.log(`off p21 ${initial}`);
	});
	$effect(() => {
		console.log(`run e21 ${initial} ${!x}`);
		return () => console.log(`off e21 ${initial}`);
	});
	$effect(() => {
		console.log(`run g21 ${initial} ${c}`);
		return () => console.log(`off g21 ${initial}`);
	});
</script>

<i title={c}>{(x || c)}</i><i title={(a && x)}>{y}</i>
