<script>
	let { a: x, 'b-c': y, 1: z, 0x10: w, d } = $props();
	$effect(() => { const v0 = x; console.log({ effect: 0, value: v0 }); });
	$effect(() => { const v0 = y; console.log({ effect: 1, value: v0 }); });
	$effect(() => { const v0 = z; console.log({ effect: 2, value: v0 }); });
	$effect(() => { const v0 = d; console.log({ effect: 3, value: v0 }); });
	$effect(() => { const v0 = w; console.log({ effect: 4, value: v0 }); });

	export const ops = {
		c0: () => x,
		c1: () => y,
		c2: () => z,
		c3: () => d,
		c4: () => w,
		c7: () => x,
		c8: () => y,
		c10: () => { y = 'local'; },
		c11: () => y,
	};
</script>
