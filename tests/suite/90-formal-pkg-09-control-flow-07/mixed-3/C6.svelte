<script>
	let { value, x, y, a, c } = $props();
	const initial = value;
	console.log('init C6 ' + initial);
	$effect(() => {
		console.log(`run e6 ${initial} ${(y || x)}`);
		return () => console.log(`off e6 ${initial}`);
	});
</script>

<em>{(a || c)}</em>
