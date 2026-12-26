<script>
	let { value, b, c } = $props();
	const initial = value;
	console.log('init C34 ' + initial);
	$effect(() => {
		console.log(`run e34 ${initial} ${!c}`);
		return () => console.log(`off e34 ${initial}`);
	});
</script>

<em>{(b > 0)}</em>
