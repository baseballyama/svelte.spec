<script>
	let { value, x, y, c } = $props();
	const initial = value;
	console.log('init C5 ' + initial);
	$effect(() => {
		console.log(`run e5 ${initial} ${x}`);
		return () => console.log(`off e5 ${initial}`);
	});
</script>

<em>{(c && y)}</em>
