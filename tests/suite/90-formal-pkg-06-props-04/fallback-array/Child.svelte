<script>
	let { a = evaluate(0, () => ([1, { z: 2 }, [3]])), b = $bindable(evaluate(1, () => ([1, { z: 2 }, [3]]))) } = $props();
	$effect(() => { const v0 = a; const v1 = v0[0]; console.log({ effect: 0, value: v1 }); });
	$effect(() => { const v0 = a; const v1 = v0[1]; const v2 = v1.z; console.log({ effect: 1, value: v2 }); });
	$effect(() => { const v0 = a; const v1 = v0[2]; const v2 = v1.length; console.log({ effect: 2, value: v2 }); });
	$effect(() => { const v0 = a; const v1 = v0.length; console.log({ effect: 3, value: v1 }); });
	$effect(() => { const v0 = a; const v1 = v0[3]; console.log({ effect: 4, value: v1 }); });
	$effect(() => { const v0 = b; const v1 = v0[0]; console.log({ effect: 5, value: v1 }); });
	$effect(() => { const v0 = b; const v1 = v0[1]; const v2 = v1.z; console.log({ effect: 6, value: v2 }); });
	$effect(() => { const v0 = b; const v1 = v0[2]; const v2 = v1.length; console.log({ effect: 7, value: v2 }); });
	$effect(() => { const v0 = b; const v1 = v0.length; console.log({ effect: 8, value: v1 }); });
	$effect(() => { const v0 = b; const v1 = v0[3]; console.log({ effect: 9, value: v1 }); });

	function evaluate(k, f) {
		console.log({ fallback: k });
		return f();
	}

	export const ops = {
		c0: () => { const v0 = a; v0[0] = 10; },
		c1: () => { const v0 = a; const v1 = v0[1]; v1.z = 20; },
		c2: () => { const v0 = a; const v1 = v0[2]; const v2 = v1.push(30); return v2; },
		c3: () => { const v0 = a; const v1 = v0.push(40); return v1; },
		c4: () => { const v0 = a; const v1 = v0.length; return v1; },
		c5: () => { const v0 = a; const v1 = v0[3]; return v1; },
		c6: () => { const v0 = a; const v1 = v0.push(50); return v1; },
		c7: () => { const v0 = b; v0[0] = 10; },
		c8: () => { const v0 = b; const v1 = v0[1]; v1.z = 20; },
		c9: () => { const v0 = b; const v1 = v0[2]; const v2 = v1.push(30); return v2; },
		c10: () => { const v0 = b; const v1 = v0.push(40); return v1; },
		c11: () => { const v0 = b; const v1 = v0.length; return v1; },
		c12: () => { const v0 = b; const v1 = v0[3]; return v1; },
		c13: () => { const v0 = b; const v1 = v0.push(50); return v1; },
	};
</script>
