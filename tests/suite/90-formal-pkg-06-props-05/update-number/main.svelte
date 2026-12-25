<script>
	import Child from './Child.svelte';

	let s0 = $state(1);
	let s1 = $state(10);
	let s2 = $state(0);
	let child;
	$effect(() => { const v0 = s0; console.log({ effect: 3, value: v0 }); });
	$effect(() => { const v0 = s1; console.log({ effect: 4, value: v0 }); });

	export const ops = {
		p21: () => s0,
		p22: () => s1,
		p23: () => s2,
		p24: () => { s0 = 2; },
	};
	export const childOps = () => child.ops;
</script>

<Child bind:this={child} a={s0} b={s0} bind:c={() => s1, (v0) => { const v1 = (s1 = v0); const v2 = s2; s2 = v2 + 1; }} />
