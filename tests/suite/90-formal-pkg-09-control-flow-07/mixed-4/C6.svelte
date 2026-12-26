<script>
	let { value, x, y, a } = $props();
	const initial = value;
	console.log('init C6 ' + initial);
	$effect.pre(() => {
		console.log(`run p6 ${initial} ${(y && x)}`);
		return () => console.log(`off p6 ${initial}`);
	});
</script>

<em>{(x > 2)}</em>
