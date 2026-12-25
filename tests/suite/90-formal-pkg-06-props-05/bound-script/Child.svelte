<script>
	let s3 = $state(0);
	let { a = $bindable(), b = $bindable(), c = $bindable(), d } = $props();
	a = 5;
	b = { x: 1, y: { z: 2 } };
	c = 6;
	d = 7;
	$effect(() => { const v0 = a; console.log({ effect: 0, value: v0 }); });
	$effect(() => { const v0 = b; const v1 = v0.x; console.log({ effect: 1, value: v1 }); });
	$effect(() => { const v0 = c; console.log({ effect: 2, value: v0 }); });
	$effect(() => { const v0 = d; console.log({ effect: 3, value: v0 }); });

	export const ops = {
		c0: () => { const v0 = b; v0.x = 10; },
		c1: () => { const v0 = b; const v1 = v0.y; v1.z = 20; },
	};
</script>
