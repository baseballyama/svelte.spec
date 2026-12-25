<script>
	let { a = $bindable(), b = $bindable(), c } = $props();
	$effect(() => { const v0 = a; console.log({ effect: 0, value: v0 }); });
	$effect(() => { const v0 = b; console.log({ effect: 1, value: v0 }); });
	$effect(() => { const v0 = c; console.log({ effect: 2, value: v0 }); });

	export const ops = {
		c0: () => { a = 5; },
		c2: () => { b = 6; },
		c3: () => b,
		c5: () => { c = 7; },
		c8: () => b,
		c9: () => { b = 9; },
		c10: () => b,
	};
</script>
