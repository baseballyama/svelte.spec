<script>
	let { value, x, b } = $props();
	const initial = value;
	console.log('init C24 ' + initial);
	$effect(() => {
		console.log(`run e24 ${initial} ${!b}`);
		return () => console.log(`off e24 ${initial}`);
	});
</script>

<em>{b}</em>
