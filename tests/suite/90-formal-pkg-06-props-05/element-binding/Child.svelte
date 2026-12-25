<script>
	let { a, b } = $props();
	$effect(() => { const v0 = a; console.log({ effect: 0, value: v0 }); });
	$effect(() => { const v0 = b; console.log({ effect: 1, value: v0 }); });

	export const ops = {
		c0: () => a,
		c2: () => b,
		c5: () => a,
		c7: () => b,
	};
</script>

<input data-prop="a" bind:value={a} />
<input data-prop="b" bind:value={b} />
