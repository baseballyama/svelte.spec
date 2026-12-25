<script>
	let { a = evaluate(0, () => ({ x: 1, y: { z: 2 } })), b = $bindable(evaluate(1, () => ({ x: 1, y: { z: 2 } }))) } = $props();
	$effect(() => { const v0 = a; const v1 = v0.x; console.log({ effect: 0, value: v1 }); });
	$effect(() => { const v0 = a; const v1 = v0.y; const v2 = v1.z; console.log({ effect: 1, value: v2 }); });
	$effect(() => { const v0 = b; const v1 = v0.x; console.log({ effect: 2, value: v1 }); });
	$effect(() => { const v0 = b; const v1 = v0.y; const v2 = v1.z; console.log({ effect: 3, value: v2 }); });

	function evaluate(k, f) {
		console.log({ fallback: k });
		return f();
	}

	export const ops = {
		c0: () => { const v0 = a; v0.x = 10; },
		c1: () => { const v0 = a; const v1 = v0.x; return v1; },
		c2: () => { const v0 = a; const v1 = v0.y; v1.z = 20; },
		c3: () => { const v0 = a; const v1 = v0.y; const v2 = v1.z; return v2; },
		c4: () => { const v0 = b; v0.x = 10; },
		c5: () => { const v0 = b; const v1 = v0.x; return v1; },
		c6: () => { const v0 = b; const v1 = v0.y; v1.z = 20; },
		c7: () => { const v0 = b; const v1 = v0.y; const v2 = v1.z; return v2; },
	};
</script>
