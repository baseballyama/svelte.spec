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
		c1: () => { const v0 = c; const v1 = (c = 1); const v2 = c--; return v2; },
		c3: () => { const v0 = b; const v1 = (b = 5); const v2 = b++; return v2; },
		c4: () => { const v0 = a; const v1 = (a = 1); const v2 = a--; return v2; },
		c5: () => { const v0 = d; d = undefined; },
		c7: () => d,
		c10: () => { const v0 = a; a = 0; },
		c11: () => { const v0 = c; c = 0; },
		c12: () => { const v0 = c; const v1 = (c = 1); const v2 = ++c; return v2; },
		c13: () => { const v0 = b; b = undefined; },
		c14: () => a,
		c16: () => { const v0 = c; c = 0; },
		c18: () => { const v0 = b; b = undefined; },
		c19: () => c,
		c21: () => { const v0 = a; const v1 = (a = 1); const v2 = --a; return v2; },
		c22: () => b,
		c24: () => b,
		c26: () => { const v0 = a; a = undefined; },
		c28: () => d,
		c30: () => d,
		c31: () => { const v0 = b; b = undefined; },
		c32: () => { const v0 = d; d = 1; },
		c33: () => { const v0 = a; a = undefined; },
		c34: () => { const v0 = b; const v1 = (b = 1); const v2 = ++b; return v2; },
		c35: () => c,
		c36: () => { const v0 = a; const v1 = (a = 1); const v2 = a++; return v2; },
		c37: () => b,
	};
</script>
