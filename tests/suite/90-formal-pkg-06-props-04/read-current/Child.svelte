<script>
	let { a, b } = $props();
	$effect(() => { const v0 = a; console.log({ effect: 0, value: v0 }); });
	$effect(() => { const v0 = b; console.log({ effect: 1, value: v0 }); });

	export const ops = {
		c1: () => a,
		c2: () => b,
		c4: () => a,
		c5: () => b,
		c6: () => { b = 0; },
		c7: () => b,
		c9: () => b,
	};
</script>
