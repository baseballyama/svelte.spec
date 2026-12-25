<script>
	let { a = evaluate(0, () => 'A'), b = $bindable(evaluate(1, () => 'B')), c = evaluate(2, () => 'C'), d = $bindable(evaluate(3, () => 'D')), e = evaluate(4, () => 'E') } = $props();

	function evaluate(k, f) {
		console.log({ fallback: k });
		return f();
	}

	export const ops = {
		c0: () => c,
		c1: () => d,
		c3: () => c,
		c4: () => d,
		c6: () => c,
		c7: () => d,
		c8: () => c,
		c9: () => d,
		c10: () => { d = 0; },
		c11: () => { e = 0; },
	};
</script>
