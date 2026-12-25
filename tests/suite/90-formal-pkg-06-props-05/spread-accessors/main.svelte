<script>
	import Child from './Child.svelte';

	let s0 = $state(1);
	let s1 = $state(0);
	let s2 = $state(1);
	const object = {
		get a() { return s0; }, set a(v0) { s0 = v0; const v2 = s1; s1 = v2 + 1; },
		get b() { return s0; }, set b(v0) { s0 = v0; const v2 = s1; s1 = v2 + 1; },
		get c() { return s0; }, set c(v0) { s0 = v0; const v2 = s1; s1 = v2 + 1; },
		get d() { return s0; }
	};
	let child;
	$effect(() => { const v0 = s0; console.log({ effect: 4, value: v0 }); });
	$effect(() => { const v0 = s1; console.log({ effect: 5, value: v0 }); });
	$effect(() => { const v0 = s2; console.log({ effect: 6, value: v0 }); });

	export const ops = {
		p3: () => s0,
		p4: () => s1,
		p5: () => s2,
		p11: () => s0,
		p12: () => s1,
		p13: () => { s2 = 9; },
	};
	export const childOps = () => child.ops;
</script>

<Child bind:this={child} {...object} b={s2} />
