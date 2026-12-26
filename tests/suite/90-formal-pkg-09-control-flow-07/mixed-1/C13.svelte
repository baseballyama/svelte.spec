<script>
	let { value, a, b, c } = $props();
	const initial = value;
	console.log('init C13 ' + initial);
	$effect.pre(() => {
		console.log(`run p13 ${initial} ${b}`);
		return () => console.log(`off p13 ${initial}`);
	});
	$effect(() => {
		console.log(`run e13 ${initial} ${(b && c)}`);
		return () => console.log(`off e13 ${initial}`);
	});
</script>

<em>{(a || c)}</em>
