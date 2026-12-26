<script>
	let { value, a, b, c } = $props();
	const initial = value;
	console.log('init C10 ' + initial);
	$effect.pre(() => {
		console.log(`run p10 ${initial} ${!a}`);
		return () => console.log(`off p10 ${initial}`);
	});
	$effect(() => {
		console.log(`run e10 ${initial} ${a}`);
		return () => console.log(`off e10 ${initial}`);
	});
</script>

<em>{c}</em>
