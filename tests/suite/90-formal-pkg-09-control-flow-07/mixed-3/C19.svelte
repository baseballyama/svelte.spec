<script>
	let { value, x, y, a, b, c } = $props();
	const initial = value;
	console.log('init C19 ' + initial);
	$effect.pre(() => {
		console.log(`run p19 ${initial} ${(y || c)}`);
		return () => console.log(`off p19 ${initial}`);
	});
	$effect(() => {
		console.log(`run e19 ${initial} ${x}`);
		return () => console.log(`off e19 ${initial}`);
	});
</script>

<em>{(b > 1)}</em>
