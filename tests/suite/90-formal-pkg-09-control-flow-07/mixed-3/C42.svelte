<script>
	let { value, y } = $props();
	const initial = value;
	console.log('init C42 ' + initial);
	$effect(() => {
		console.log(`run e42 ${initial} ${y}`);
		return () => console.log(`off e42 ${initial}`);
	});
</script>

<em>{!y}</em>
