<script>
	let { a = evaluate(() => ([0, { z: 0 }])), b = $bindable(evaluate(() => ([0, { z: 0 }]))) } = $props();
	$effect(() => { const v0 = a; const v1 = v0[0]; console.log({ effect: 0, value: v1 }); });
	$effect(() => { const v0 = a; const v1 = v0[1]; const v2 = v1.z; console.log({ effect: 1, value: v2 }); });
	$effect(() => { const v0 = a; const v1 = v0.length; console.log({ effect: 2, value: v1 }); });
	$effect(() => { const v0 = b; const v1 = v0[0]; console.log({ effect: 3, value: v1 }); });
	$effect(() => { const v0 = b; const v1 = v0[1]; const v2 = v1.z; console.log({ effect: 4, value: v2 }); });
	$effect(() => { const v0 = b; const v1 = v0.length; console.log({ effect: 5, value: v1 }); });

	function evaluate(f) {
		return f();
	}

	export const ops = {
		c0: () => { a = [1, { z: 2 }]; },
		c1: () => { const v0 = a; v0[0] = 10; },
		c2: () => { const v0 = a; const v1 = v0[1]; v1.z = 20; },
		c3: () => { const v0 = a; const v1 = v0.push(30); return v1; },
		c4: () => { b = [1, { z: 2 }]; },
		c5: () => { const v0 = b; v0[0] = 10; },
		c6: () => { const v0 = b; const v1 = v0[1]; v1.z = 20; },
		c7: () => { const v0 = b; const v1 = v0.push(30); return v1; },
	};
</script>
