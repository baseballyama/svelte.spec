<script>
	let { a = evaluate(0, () => 'fallback'), b = evaluate(1, () => 'fallback'), c = evaluate(2, () => 'fallback'), d = evaluate(3, () => 'fallback'), e = evaluate(4, () => 'fallback'), f = evaluate(5, () => 'fallback'), g = $bindable(evaluate(6, () => 'fallback')), h = $bindable(evaluate(7, () => 'fallback')), i = $bindable(evaluate(8, () => 'fallback')), j, k = $bindable() } = $props();

	function evaluate(k, f) {
		console.log({ fallback: k });
		return f();
	}

	export const ops = {
		c0: () => a,
		c1: () => b,
		c2: () => c,
		c3: () => d,
		c4: () => e,
		c5: () => f,
		c6: () => g,
		c7: () => h,
		c8: () => i,
		c9: () => j,
		c10: () => k,
	};
</script>
