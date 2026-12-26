<script>
	let { value, y, a, c } = $props();
	const initial = value;
	console.log('init C7 ' + initial);
	$effect(() => {
		console.log(`run e7 ${initial} ${!c}`);
		return () => console.log(`off e7 ${initial}`);
	});
</script>

<em>{a}</em>
