<script>
	let { value, y, a, b, c } = $props();
	const initial = value;
	console.log('init C12 ' + initial);
	$effect.pre(() => {
		console.log(`run p12 ${initial} ${(y && a)}`);
		return () => console.log(`off p12 ${initial}`);
	});
</script>

<em>{(y || b)}</em>
