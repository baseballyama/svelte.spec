<script>
	let { value, x, a, b, c } = $props();
	const initial = value;
	console.log('init C41 ' + initial);
	$effect.pre(() => {
		console.log(`run p41 ${initial} ${(a || b)}`);
		return () => console.log(`off p41 ${initial}`);
	});
	$effect(() => {
		console.log(`run e41 ${initial} ${c}`);
		return () => console.log(`off e41 ${initial}`);
	});
</script>

<em>{(x > 1)}</em>
