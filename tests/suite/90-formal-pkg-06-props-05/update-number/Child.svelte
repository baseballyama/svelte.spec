<script>
	let { a, b = $bindable(), c = $bindable() } = $props();
	$effect(() => { const v0 = a; console.log({ effect: 0, value: v0 }); });
	$effect(() => { const v0 = b; console.log({ effect: 1, value: v0 }); });
	$effect(() => { const v0 = c; console.log({ effect: 2, value: v0 }); });

	export const ops = {
		c0: () => a++,
		c1: () => a,
		c2: () => ++a,
		c3: () => --a,
		c4: () => a--,
		c5: () => a--,
		c6: () => a,
		c7: () => b++,
		c8: () => b,
		c9: () => ++b,
		c10: () => --b,
		c11: () => b--,
		c12: () => b--,
		c13: () => b,
		c14: () => c++,
		c15: () => c,
		c16: () => ++c,
		c17: () => --c,
		c18: () => c--,
		c19: () => c--,
		c20: () => c,
	};
</script>
