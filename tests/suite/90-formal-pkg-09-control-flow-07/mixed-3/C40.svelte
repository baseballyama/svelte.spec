<script>
	let { value, a, b, c } = $props();
	const initial = value;
	console.log('init C40 ' + initial);
	$effect(() => {
		console.log(`run e40 ${initial} ${(b && a)}`);
		return () => console.log(`off e40 ${initial}`);
	});
</script>

<em>{(c && a)}</em>
