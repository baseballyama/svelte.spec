<script>
	let { value, a, c } = $props();
	const initial = value;
	console.log('init C29 ' + initial);
	$effect(() => {
		console.log(`run e29 ${initial} ${a}`);
		return () => console.log(`off e29 ${initial}`);
	});
</script>

<em>{a}</em>
