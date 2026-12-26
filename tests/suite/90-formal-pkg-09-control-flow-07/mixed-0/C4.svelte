<script>
	let { value, x, b, c } = $props();
	const initial = value;
	console.log('init C4 ' + initial);
	$effect(() => {
		console.log(`run e4 ${initial} ${c}`);
		return () => console.log(`off e4 ${initial}`);
	});
</script>

<em>{x}</em>
