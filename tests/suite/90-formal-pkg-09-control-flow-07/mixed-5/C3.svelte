<script>
	let { value, x, a, c } = $props();
	const initial = value;
	console.log('init C3 ' + initial);
	$effect(() => {
		console.log(`run e3 ${initial} ${!c}`);
		return () => console.log(`off e3 ${initial}`);
	});
</script>

<em>{(a || x)}</em>
