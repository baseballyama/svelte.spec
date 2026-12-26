<script>
	let { value, x, a, c } = $props();
	const initial = value;
	console.log('init C17 ' + initial);
	$effect.pre(() => {
		console.log(`run p17 ${initial} ${a}`);
		return () => console.log(`off p17 ${initial}`);
	});
	$effect(() => {
		console.log(`run e17 ${initial} ${(a && x)}`);
		return () => console.log(`off e17 ${initial}`);
	});
</script>

<em>{c}</em>
