<script>
	let s1 = $state(1);
	let s2 = $state(1);
	let { a = evaluate(0, () => s1), b = $bindable(evaluate(1, () => { const v0 = s1; return v0 % 2; })) } = $props();
	$effect(() => { const v0 = a; console.log({ effect: 0, value: v0 }); });
	$effect(() => { const v0 = b; console.log({ effect: 1, value: v0 }); });

	function evaluate(k, f) {
		console.log({ fallback: k });
		return f();
	}

	export const ops = {
		c0: () => { s1 = 2; },
		c1: () => a,
		c2: () => { s2 = 5; },
		c3: () => { s1 = 4; },
		c5: () => { s1 = 7; },
		c6: () => a,
		c8: () => { s1 = 8; },
	};
</script>
