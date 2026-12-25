<script>
	let { a, b = evaluate(() => 'B') } = $props();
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
		c8: () => a,
		c10: () => b,
	};
</script>
