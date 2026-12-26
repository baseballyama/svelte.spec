<script>
	let { value, y, a } = $props();
	const initial = value;
	console.log('init C44 ' + initial);
	$effect(() => {
		console.log(`run e44 ${initial} ${y}`);
		return () => console.log(`off e44 ${initial}`);
	});
</script>

<em>{(y && a)}</em>
