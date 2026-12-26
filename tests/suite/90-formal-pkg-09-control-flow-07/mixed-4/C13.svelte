<script>
	let { value, x, y } = $props();
	const initial = value;
	console.log('init C13 ' + initial);
	$effect(() => {
		console.log(`run e13 ${initial} ${(x || x)}`);
		return () => console.log(`off e13 ${initial}`);
	});
</script>

<em>{y}</em>
