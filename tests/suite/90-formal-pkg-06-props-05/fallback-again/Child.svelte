<script>
	let { a = evaluate(() => 'A'), b = $bindable(evaluate(() => 'B')) } = $props();
	$effect(() => { const v0 = a; console.log({ effect: 0, value: v0 }); });
	$effect(() => { const v0 = b; console.log({ effect: 1, value: v0 }); });

	function evaluate(f) {
		return f();
	}

	export const ops = {
		c0: () => { a = 5; },
		c1: () => { b = 6; },
		c2: () => a,
		c3: () => b,
		c5: () => a,
		c7: () => a,
		c8: () => b,
		c9: () => { a = 7; },
		c11: () => { b = 8; },
	};
</script>
