<script>
	import Child from './Child.svelte';

	let s0 = $state(1);
	let s1 = $state(1);
	let child;
	$effect(() => { const v0 = s0; console.log({ effect: 4, value: v0 }); });
	$effect(() => { const v0 = s1; console.log({ effect: 5, value: v0 }); });

	export const ops = {
		p0: () => s0,
		p1: () => s0,
		p3: () => s0,
		p7: () => { s0 = 0; },
		p10: () => { s0 = 2; },
		p11: () => s0,
		p14: () => s0,
		p16: () => s0,
		p17: () => s1,
		p24: () => s0,
		p26: () => s1,
		p27: () => { s1 = 1; },
		p30: () => s0,
		p32: () => { s0 = 2; },
	};
	export const childOps = () => child.ops;
</script>

<Child bind:this={child} a={s0} b={s1} bind:c={s0} bind:d={s1} />
