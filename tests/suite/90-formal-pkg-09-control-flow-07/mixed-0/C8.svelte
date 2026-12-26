<script>
	let { value, b } = $props();
	const initial = value;
	console.log('init C8 ' + initial);
	$effect(() => {
		console.log(`run e8 ${initial} ${b}`);
		return () => console.log(`off e8 ${initial}`);
	});
</script>

<em>{b}</em>
