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
		c0: () => { s1 = 2; },
		c2: () => { s1 = undefined; },
		c4: () => d,
		c6: () => { b = undefined; },
		c7: () => c,
		c9: () => { b = 6; },
		c11: () => { s1 = 1; },
		c14: () => a,
		c16: () => c,
		c18: () => { s1 = undefined; },
		c23: () => { c = 6; },
		c24: () => { s1 = undefined; },
		c25: () => { s1 = 1; },
		c28: () => a,
		c29: () => { s1 = 2; },
		c30: () => { s1 = 3; },
	};
</script>
