<script>
	let { a = $bindable(), b = $bindable(), c, d = $bindable() } = $props();
	$effect(() => { const v0 = a; console.log({ effect: 0, value: v0 }); });
	$effect(() => { const v0 = b; console.log({ effect: 1, value: v0 }); });
	$effect(() => { const v0 = c; console.log({ effect: 2, value: v0 }); });
	$effect(() => { const v0 = d; console.log({ effect: 3, value: v0 }); });

	export const ops = {
		c0: () => { b = 5; },
		c1: () => { c = 6; },
		c2: () => { d = 7; },
		c6: () => { a = 8; },
		c7: () => a,
		c8: () => b,
		c9: () => c,
		c10: () => d,
	};
</script>
