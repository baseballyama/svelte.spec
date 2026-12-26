<script>
	let { value, x, b } = $props();
	const initial = value;
	console.log('init C6 ' + initial);
	$effect.pre(() => {
		console.log(`run p6 ${initial} ${x}`);
		return () => console.log(`off p6 ${initial}`);
	});
</script>

<em>{(b > 1)}</em>
