<script>
	import Child from './Child.svelte';

	let s0 = $state(1);
	let s1 = $state(1);
	let child;
	$effect(() => { const v0 = s0; console.log({ effect: 4, value: v0 }); });
	$effect(() => { const v0 = s1; console.log({ effect: 5, value: v0 }); });

	export const ops = {
		p2: () => { s0 = 0; },
		p3: () => s1,
		p4: () => s1,
		p9: () => s1,
		p10: () => s1,
		p12: () => s0,
		p14: () => s0,
		p23: () => { s0 = 1; },
		p24: () => s1,
		p27: () => s0,
		p28: () => { s1 = 0; },
		p30: () => s1,
		p31: () => s0,
	};
	export const childOps = () => child.ops;
</script>

<Child bind:this={child} a={s0} b={s1} bind:c={s0} bind:d={s1} />
