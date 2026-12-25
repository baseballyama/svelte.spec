<script>
	let { a = $bindable(), b = $bindable(evaluate(1, () => 'fallback')), c = $bindable(evaluate(2, () => 'fallback')), d = $bindable(evaluate(3, () => 'fallback')) } = $props();
	$effect(() => { const v0 = a; console.log({ effect: 0, value: v0 }); });
	$effect(() => { const v0 = b; console.log({ effect: 1, value: v0 }); });
	$effect(() => { const v0 = c; console.log({ effect: 2, value: v0 }); });
	$effect(() => { const v0 = d; console.log({ effect: 3, value: v0 }); });

	function evaluate(k, f) {
		console.log({ fallback: k });
		return f();
	}

	export const ops = {
		c0: () => a,
		c1: () => b,
		c2: () => c,
		c3: () => d,
		c5: () => d,
	};
</script>
