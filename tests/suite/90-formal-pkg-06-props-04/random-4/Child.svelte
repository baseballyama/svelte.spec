<script>
	let s1 = $state(1);
	let { a = evaluate(0, () => s1), b = evaluate(1, () => s1), c = $bindable(evaluate(2, () => s1)), d = evaluate(3, () => s1) } = $props();
	$effect(() => { const v0 = a; console.log({ effect: 0, value: v0 }); });
	$effect(() => { const v0 = b; console.log({ effect: 1, value: v0 }); });
	$effect(() => { const v0 = c; console.log({ effect: 2, value: v0 }); });
	$effect(() => { const v0 = d; console.log({ effect: 3, value: v0 }); });

	function evaluate(k, f) {
		console.log({ fallback: k });
		return f();
	}

	export const ops = {
		c0: () => { c = undefined; },
		c1: () => d,
		c4: () => { b = 6; },
		c6: () => a,
		c11: () => c,
		c14: () => { b = undefined; },
		c15: () => c,
		c17: () => { b = undefined; },
		c18: () => d,
		c22: () => { s1 = undefined; },
		c24: () => a,
		c28: () => a,
		c29: () => d,
		c30: () => { b = 5; },
		c32: () => { b = 6; },
		c33: () => b,
		c35: () => a,
	};
</script>
