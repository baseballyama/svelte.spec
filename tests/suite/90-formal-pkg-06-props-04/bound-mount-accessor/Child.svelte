<script>
	let { a = $bindable(evaluate(0, () => 'A')), b = $bindable(evaluate(1, () => 'B')) } = $props();
	$effect(() => { const v0 = a; console.log({ effect: 0, value: v0 }); });
	$effect(() => { const v0 = b; console.log({ effect: 1, value: v0 }); });

	function evaluate(k, f) {
		console.log({ fallback: k });
		return f();
	}

	export const ops = {
		c0: () => a,
		c2: () => a,
		c4: () => b,
	};
</script>
