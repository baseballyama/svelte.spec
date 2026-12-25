<script>
	import Child from './Child.svelte';

	let s0 = $state(1);
	let s1 = $state(1);
	let child;
	$effect(() => { const v0 = s0; console.log({ effect: 4, value: v0 }); });
	$effect(() => { const v0 = s1; console.log({ effect: 5, value: v0 }); });

	export const ops = {
		p1: () => s1,
		p3: () => { s0 = 3; },
		p4: () => s1,
		p9: () => { s1 = 2; },
		p11: () => { s1 = 0; },
		p13: () => { s1 = 3; },
		p17: () => s0,
		p21: () => s1,
		p22: () => s0,
		p24: () => { s1 = 2; },
		p26: () => { s1 = 2; },
		p27: () => { s0 = 0; },
		p29: () => { s1 = 0; },
		p31: () => s1,
		p32: () => { s1 = 3; },
	};
	export const childOps = () => child.ops;
</script>

<Child bind:this={child} a={s0} b={s1} bind:c={s0} bind:d={s1} />
