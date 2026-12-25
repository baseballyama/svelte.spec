<script>
	let { a, b = $bindable(), c, d } = $props();
	$effect(() => { const v0 = a; console.log({ effect: 0, value: v0 }); });
	$effect(() => { const v0 = b; console.log({ effect: 1, value: v0 }); });
	$effect(() => { const v0 = c; console.log({ effect: 2, value: v0 }); });
	$effect(() => { const v0 = d; console.log({ effect: 3, value: v0 }); });

	export const ops = {
		c0: () => { a = 5; },
		c1: () => a,
		c2: () => { b = 5; },
		c3: () => b,
		c4: () => { c = 5; },
		c5: () => c,
		c6: () => { d = 5; },
		c7: () => d,
		c11: () => a,
		c12: () => b,
		c13: () => { a = 6; },
		c14: () => { a = 5; },
		c16: () => a,
		c17: () => b,
		c18: () => c,
		c19: () => d,
		c20: () => { a = 3; },
		c21: () => { b = undefined; },
		c23: () => b,
		c24: () => d,
	};
</script>
