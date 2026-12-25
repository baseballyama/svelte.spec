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
		c8: () => { b = 5; },
		c9: () => { c = 6; },
		c15: () => { c = 5; },
		c16: () => d,
		c18: () => { s1 = 1; },
		c22: () => { s1 = 2; },
		c26: () => d,
		c27: () => { b = undefined; },
		c29: () => b,
		c31: () => d,
		c32: () => { s1 = 2; },
		c33: () => a,
	};
</script>
