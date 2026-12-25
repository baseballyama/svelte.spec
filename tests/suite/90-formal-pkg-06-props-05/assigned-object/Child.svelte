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
		c0: () => { a = { x: 1, y: { z: 2 } }; },
		c1: () => { const v0 = a; v0.x = 10; },
		c2: () => { const v0 = a; const v1 = v0.x; return v1; },
		c3: () => { const v0 = a; const v1 = v0.y; v1.z = 20; },
		c4: () => { const v0 = { x: 3, y: 0 }; const v1 = (a = v0); const v2 = a; const v3 = v0 === v2; return v3; },
		c5: () => { b = { x: 1, y: { z: 2 } }; },
		c6: () => { const v0 = b; v0.x = 10; },
		c7: () => { const v0 = b; const v1 = v0.x; return v1; },
		c8: () => { const v0 = b; const v1 = v0.y; v1.z = 20; },
		c9: () => { const v0 = { x: 3, y: 0 }; const v1 = (b = v0); const v2 = b; const v3 = v0 === v2; return v3; },
	};
</script>
