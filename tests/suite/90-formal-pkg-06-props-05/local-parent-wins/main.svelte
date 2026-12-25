<script>
	import Child from './Child.svelte';

	let s0 = $state(1);
	let s1 = $state(1);
	const p0 = $derived.by(() => { const v0 = s0; return v0 % 2; });
	let child;
	$effect(() => { const v0 = s0; console.log({ effect: 4, value: v0 }); });

	export const ops = {
		p8: () => s0,
		p9: () => { s0 = 1; },
		p10: () => { s1 = 2; },
		p15: () => { s0 = 3; },
		p22: () => { s0 = 4; },
	};
	export const childOps = () => child.ops;
</script>

<Child bind:this={child} a={s0} b={s0} bind:c={() => s0 % 2, () => {}} d={p0} />
