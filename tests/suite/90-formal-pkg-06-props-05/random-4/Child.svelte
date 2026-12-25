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
		c2: () => { const v0 = d; d = 0; },
		c4: () => { const v0 = b; b = 1; },
		c5: () => { const v0 = b; const v1 = (b = 1); const v2 = --b; return v2; },
		c6: () => a,
		c8: () => { const v0 = c; c = undefined; },
		c9: () => { const v0 = b; const v1 = (b = 1); const v2 = b--; return v2; },
		c12: () => b,
		c13: () => { const v0 = a; const v1 = (a = 5); const v2 = a--; return v2; },
		c15: () => { const v0 = b; b = 0; },
		c18: () => { const v0 = a; a = 1; },
		c19: () => c,
		c20: () => d,
		c21: () => { const v0 = d; const v1 = (d = 1); const v2 = ++d; return v2; },
		c22: () => { const v0 = a; a = 0; },
		c23: () => { const v0 = c; c = 1; },
		c25: () => { const v0 = c; c = 1; },
		c28: () => { const v0 = b; const v1 = (b = 5); const v2 = ++b; return v2; },
		c29: () => a,
		c31: () => { const v0 = d; d = 1; },
		c33: () => { const v0 = c; const v1 = (c = 5); const v2 = ++c; return v2; },
	};
</script>
