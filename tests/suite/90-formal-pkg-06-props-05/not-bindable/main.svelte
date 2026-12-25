<script>
	import Child from './Child.svelte';

	let s0 = $state(1);
	let s1 = $state();
	let s2 = $state(0);
	let child;
	$effect(() => { const v0 = s0; console.log({ effect: 2, value: v0 }); });
	$effect(() => { const v0 = s1; console.log({ effect: 3, value: v0 }); });

	export const ops = {
		p4: () => s0,
		p5: () => s1,
		p6: () => s2,
		p7: () => { s0 = 2; },
		p9: () => { s1 = 3; },
		p11: () => { s1 = undefined; },
		p12: () => s2,
	};
	export const childOps = () => child.ops;
</script>

<Child bind:this={child} bind:a={() => s0, (v0) => { const v1 = (s0 = v0); const v2 = s2; s2 = v2 + 1; }} bind:b={s1} />
