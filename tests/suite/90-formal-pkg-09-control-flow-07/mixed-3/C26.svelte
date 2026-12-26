<script>
	let { value, x, b, c } = $props();
	const initial = value;
	console.log('init C26 ' + initial);
	$effect(() => {
		console.log(`run e26 ${initial} ${c}`);
		return () => console.log(`off e26 ${initial}`);
	});
</script>

<em>{b}</em>
