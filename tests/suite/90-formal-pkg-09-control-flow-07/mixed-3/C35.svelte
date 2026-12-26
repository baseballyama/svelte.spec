<script>
	let { value, x, y, b } = $props();
	const initial = value;
	console.log('init C35 ' + initial);
	$effect(() => {
		console.log(`run e35 ${initial} ${x}`);
		return () => console.log(`off e35 ${initial}`);
	});
</script>

<em>{(y || b)}</em>
