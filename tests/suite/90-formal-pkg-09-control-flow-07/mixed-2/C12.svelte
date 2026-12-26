<script>
	let { value, a, b } = $props();
	const initial = value;
	console.log('init C12 ' + initial);
	$effect.pre(() => {
		console.log(`run p12 ${initial} ${!a}`);
		return () => console.log(`off p12 ${initial}`);
	});
	$effect(() => {
		console.log(`run e12 ${initial} ${(b || a)}`);
		return () => console.log(`off e12 ${initial}`);
	});
</script>

<em>{b}</em>
