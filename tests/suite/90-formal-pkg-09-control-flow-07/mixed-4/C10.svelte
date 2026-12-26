<script>
	let { value, x, y, b } = $props();
	const initial = value;
	console.log('init C10 ' + initial);
	$effect(() => {
		console.log(`run e10 ${initial} ${y}`);
		return () => console.log(`off e10 ${initial}`);
	});
</script>

<em>{(x > 2)}</em>
