<script>
	let { value, x, y, a, c } = $props();
	const initial = value;
	console.log('init C15 ' + initial);
	$effect.pre(() => {
		console.log(`run p15 ${initial} ${(a || c)}`);
		return () => console.log(`off p15 ${initial}`);
	});
	$effect(() => {
		console.log(`run e15 ${initial} ${x}`);
		return () => console.log(`off e15 ${initial}`);
	});
</script>

<em>{(x || y)}</em>
