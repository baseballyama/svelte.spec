<script>
	let { value, y, b } = $props();
	const initial = value;
	console.log('init C2 ' + initial);
	$effect(() => {
		console.log(`run e2 ${initial} ${!b}`);
		return () => console.log(`off e2 ${initial}`);
	});
</script>

<em>{y}</em>
