<script>
	let { value, y } = $props();
	const initial = value;
	console.log('init C1 ' + initial);
	$effect(() => {
		console.log(`run e1 ${initial} ${y}`);
		return () => console.log(`off e1 ${initial}`);
	});
</script>

<em>{!y}</em>
