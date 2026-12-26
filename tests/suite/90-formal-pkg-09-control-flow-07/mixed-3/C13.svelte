<script>
	let { value, x, c } = $props();
	const initial = value;
	console.log('init C13 ' + initial);
	$effect.pre(() => {
		console.log(`run p13 ${initial} ${(c || c)}`);
		return () => console.log(`off p13 ${initial}`);
	});
</script>

<em>{!x}</em>
