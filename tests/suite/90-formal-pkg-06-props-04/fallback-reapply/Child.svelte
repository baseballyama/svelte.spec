<script>
	let { a = evaluate(0, () => 'A'), b = evaluate(1, () => 'B'), c = $bindable(evaluate(2, () => 'C')) } = $props();
	$effect(() => { const v0 = a; console.log({ effect: 0, value: v0 }); });
	$effect(() => { const v0 = b; console.log({ effect: 1, value: v0 }); });
	$effect(() => { const v0 = c; console.log({ effect: 2, value: v0 }); });

	function evaluate(k, f) {
		console.log({ fallback: k });
		return f();
	}

	export const ops = {
		c1: () => a,
		c2: () => b,
		c3: () => c,
		c8: () => a,
		c9: () => b,
		c10: () => c,
		c11: () => { b = 'z'; },
	};
</script>
