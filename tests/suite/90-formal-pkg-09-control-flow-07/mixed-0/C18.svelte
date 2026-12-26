<script>
	let { value, x, a, b, c } = $props();
	const initial = value;
	console.log('init C18 ' + initial);
	$effect(() => {
		console.log(`run e18 ${initial} ${b}`);
		return () => console.log(`off e18 ${initial}`);
	});
</script>

<em>{(a || c)}</em>
