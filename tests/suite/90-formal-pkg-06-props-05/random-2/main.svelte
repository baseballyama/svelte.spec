<script>
	import Child from './Child.svelte';

	let s0 = $state(1);
	let s1 = $state(1);
	let child;
	$effect(() => { const v0 = s0; console.log({ effect: 4, value: v0 }); });
	$effect(() => { const v0 = s1; console.log({ effect: 5, value: v0 }); });

	export const ops = {
		p0: () => s0,
		p2: () => s1,
		p6: () => s0,
		p8: () => s0,
		p9: () => s1,
		p15: () => s1,
		p17: () => { s1 = 0; },
		p20: () => s1,
		p23: () => s1,
		p25: () => s1,
		p27: () => { s1 = undefined; },
		p29: () => { s1 = undefined; },
	};
	export const childOps = () => child.ops;
</script>

<Child bind:this={child} a={s0} b={s1} bind:c={s0} bind:d={s1} />
