<script>
	let { value, y, c } = $props();
	const initial = value;
	console.log('init C20 ' + initial);
	$effect.pre(() => {
		console.log(`run p20 ${initial} ${(c && y)}`);
		return () => console.log(`off p20 ${initial}`);
	});
	$effect(() => {
		console.log(`run e20 ${initial} ${y}`);
		return () => console.log(`off e20 ${initial}`);
	});
</script>

<em>{(y && y)}</em>
