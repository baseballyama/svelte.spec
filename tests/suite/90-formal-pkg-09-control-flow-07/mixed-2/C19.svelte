<script>
	let { value, x, a, b } = $props();
	const initial = value;
	console.log('init C19 ' + initial);
	$effect.pre(() => {
		console.log(`run p19 ${initial} ${(x || a)}`);
		return () => console.log(`off p19 ${initial}`);
	});
</script>

<em>{(a || b)}</em>
