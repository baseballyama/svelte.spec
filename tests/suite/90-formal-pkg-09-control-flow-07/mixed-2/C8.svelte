<script>
	let { value, x, y, c } = $props();
	const initial = value;
	console.log('init C8 ' + initial);
	$effect.pre(() => {
		console.log(`run p8 ${initial} ${(y || y)}`);
		return () => console.log(`off p8 ${initial}`);
	});
	$effect(() => {
		console.log(`run e8 ${initial} ${(c || y)}`);
		return () => console.log(`off e8 ${initial}`);
	});
</script>

<em>{(x && x)}</em>
