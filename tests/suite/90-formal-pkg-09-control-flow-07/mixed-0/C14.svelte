<script>
	let { value, x, a, c } = $props();
	const initial = value;
	console.log('init C14 ' + initial);
	$effect.pre(() => {
		console.log(`run p14 ${initial} ${(c && a)}`);
		return () => console.log(`off p14 ${initial}`);
	});
</script>

<em>{!x}</em>
