<script>
	let { value, a, b, c } = $props();
	const initial = value;
	console.log('init C5 ' + initial);
	$effect.pre(() => {
		console.log(`run p5 ${initial} ${b}`);
		return () => console.log(`off p5 ${initial}`);
	});
	$effect(() => {
		console.log(`run e5 ${initial} ${a}`);
		return () => console.log(`off e5 ${initial}`);
	});
</script>

<em>{c}</em>
