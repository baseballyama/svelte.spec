<script>
	let { a } = $props();
	const c0 = $derived.by(() => { const v0 = a; return v0 + 5; });
	$effect(() => { const v0 = a; console.log({ effect: 0, value: v0 }); });
	$effect(() => { const v0 = c0; console.log({ effect: 1, value: v0 }); });

	export const ops = {
		c2: () => a,
		c3: () => c0,
	};
</script>
