<script>
	let { a = evaluate(0, () => 'A'), b } = $props();
	$effect(() => { const v0 = a; console.log({ effect: 0, value: v0 }); });
	$effect(() => { const v0 = b; console.log({ effect: 1, value: v0 }); });

	function evaluate(k, f) {
		console.log({ fallback: k });
		return f();
	}

	export const ops = {
		c0: () => { a = 'local'; },
		c1: () => a,
		c3: () => a,
		c4: () => { a = undefined; },
		c5: () => a,
		c7: () => a,
		c9: () => a,
	};
</script>
