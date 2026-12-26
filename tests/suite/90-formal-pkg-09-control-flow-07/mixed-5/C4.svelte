<script>
	let { value, a, b } = $props();
	const initial = value;
	console.log('init C4 ' + initial);
	$effect.pre(() => {
		console.log(`run p4 ${initial} ${a}`);
		return () => console.log(`off p4 ${initial}`);
	});
</script>

<em>{!a}</em>
