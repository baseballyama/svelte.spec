<script>
	let { a = $bindable(), b = $bindable(), c = $bindable(), d = $bindable(), e = $bindable() } = $props();
	$effect(() => { const v0 = a; console.log({ effect: 0, value: v0 }); });
	$effect(() => { const v0 = b; console.log({ effect: 1, value: v0 }); });
	$effect(() => { const v0 = c; console.log({ effect: 2, value: v0 }); });
	$effect(() => { const v0 = d; console.log({ effect: 3, value: v0 }); });
	$effect(() => { const v0 = e; console.log({ effect: 4, value: v0 }); });

	export const ops = {
		c0: () => { a = 10; },
		c1: () => a,
		c3: () => { b = 11; },
		c4: () => b,
		c6: () => { c = 12; },
		c7: () => c,
		c9: () => { d = 13; },
		c10: () => d,
		c12: () => { a = 10; },
		c13: () => e = 50,
		c14: () => e,
		c15: () => { b = undefined; },
		c17: () => a,
	};
</script>
