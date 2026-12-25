<script>
	let { a = evaluate(() => 'A'), b = $bindable(evaluate(() => 'B')), c = $bindable(), d = evaluate(() => 'D') } = $props();
	$effect(() => { const v0 = a; console.log({ effect: 0, value: v0 }); });
	$effect(() => { const v0 = b; console.log({ effect: 1, value: v0 }); });
	$effect(() => { const v0 = c; console.log({ effect: 2, value: v0 }); });
	$effect(() => { const v0 = d; console.log({ effect: 3, value: v0 }); });

	function evaluate(f) {
		return f();
	}

	export const ops = {
		c0: () => { const v0 = a; const v1 = (a = 5); const v2 = a++; return v2; },
		c2: () => { const v0 = c; c = undefined; },
		c5: () => { const v0 = d; const v1 = (d = 1); const v2 = d++; return v2; },
		c6: () => { const v0 = d; d = 0; },
		c7: () => d,
		c8: () => c,
		c10: () => b,
		c12: () => { const v0 = a; const v1 = (a = 1); const v2 = a--; return v2; },
		c14: () => { const v0 = a; a = undefined; },
		c15: () => { const v0 = c; const v1 = (c = 1); const v2 = --c; return v2; },
		c16: () => { const v0 = d; d = 2; },
		c18: () => d,
		c19: () => b,
		c20: () => c,
		c23: () => { const v0 = c; c = 2; },
		c25: () => { const v0 = a; const v1 = (a = 5); const v2 = a--; return v2; },
		c28: () => { const v0 = d; d = undefined; },
		c30: () => { const v0 = b; const v1 = (b = 1); const v2 = --b; return v2; },
	};
</script>
