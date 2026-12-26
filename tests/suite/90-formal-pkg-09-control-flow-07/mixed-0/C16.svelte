<script>
	let { value, x, y, b } = $props();
	const initial = value;
	console.log('init C16 ' + initial);
	$effect(() => {
		console.log(`run e16 ${initial} ${x}`);
		return () => console.log(`off e16 ${initial}`);
	});
</script>

<em>{y}</em>
