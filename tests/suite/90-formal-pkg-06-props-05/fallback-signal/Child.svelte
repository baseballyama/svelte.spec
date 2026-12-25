<script>
	let s1 = $state(1);
	let s2 = $state(1);
	let { a = evaluate(() => { const v0 = s1; return v0 * 10; }), b = $bindable(evaluate(() => { const v0 = s1; return v0 * 10; })) } = $props();
	$effect(() => { const v0 = a; console.log({ effect: 0, value: v0 }); });
	$effect(() => { const v0 = b; console.log({ effect: 1, value: v0 }); });

	function evaluate(f) {
		return f();
	}

	export const ops = {
		c0: () => { a = 5; },
		c1: () => { b = 6; },
		c2: () => { s2 = 2; },
		c3: () => a,
		c4: () => b,
		c5: () => { s1 = 2; },
		c6: () => a,
		c7: () => b,
		c9: () => { a = 7; },
		c10: () => { b = 8; },
		c11: () => { s1 = 4; },
		c12: () => a,
		c13: () => b,
	};
</script>
