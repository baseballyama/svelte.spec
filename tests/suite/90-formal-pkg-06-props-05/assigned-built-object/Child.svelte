<script>
	let { a = evaluate(() => ({ x: 0, y: { z: 0 } })), b = $bindable(evaluate(() => ({ x: 0, y: { z: 0 } }))) } = $props();
	$effect(() => { const v0 = a; const v1 = v0.x; console.log({ effect: 0, value: v1 }); });
	$effect(() => { const v0 = a; const v1 = v0.y; const v2 = v1.z; console.log({ effect: 1, value: v2 }); });
	$effect(() => { const v0 = b; const v1 = v0.x; console.log({ effect: 2, value: v1 }); });
	$effect(() => { const v0 = b; const v1 = v0.y; const v2 = v1.z; console.log({ effect: 3, value: v2 }); });

	function evaluate(f) {
		return f();
	}

	export const ops = {
		c0: () => { const v0 = { z: 2 }; const v1 = { x: 1, y: v0 }; const v2 = (a = v1); const v3 = a; },
		c1: () => { const v0 = a; v0.x = 10; },
		c2: () => { const v0 = a; const v1 = v0.y; v1.z = 20; },
		c3: () => { const v0 = a; const v1 = v0.y; const v2 = v1.z; return v2; },
		c4: () => { const v0 = { z: 2 }; const v1 = { x: 1, y: v0 }; const v2 = (a = v1); const v3 = a; const v4 = v3.y; const v5 = (v4.z = 30); const v6 = v0.z; return v6; },
		c5: () => { const v0 = { z: 2 }; const v1 = { x: 1, y: v0 }; const v2 = (a = v1); const v3 = a; const v4 = v3.y; const v5 = v4 === v0; return v5; },
		c6: () => { const v0 = { z: 2 }; const v1 = { x: 1, y: v0 }; const v2 = (b = v1); const v3 = b; },
		c7: () => { const v0 = b; v0.x = 10; },
		c8: () => { const v0 = b; const v1 = v0.y; v1.z = 20; },
		c9: () => { const v0 = b; const v1 = v0.y; const v2 = v1.z; return v2; },
		c10: () => { const v0 = { z: 2 }; const v1 = { x: 1, y: v0 }; const v2 = (b = v1); const v3 = b; const v4 = v3.y; const v5 = (v4.z = 30); const v6 = v0.z; return v6; },
		c11: () => { const v0 = { z: 2 }; const v1 = { x: 1, y: v0 }; const v2 = (b = v1); const v3 = b; const v4 = v3.y; const v5 = v4 === v0; return v5; },
	};
</script>
