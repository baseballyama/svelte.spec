<script>
	import Child from './Child.svelte';

	let s0 = $state(1);
	let s1 = $state();
	let s2 = $state(1);
	let child;
	$effect(() => { const v0 = s0; console.log({ effect: 4, value: v0 }); });
	$effect(() => { const v0 = s1; const v1 = v0.y; const v2 = v1.z; console.log({ effect: 5, value: v2 }); });
	$effect(() => { const v0 = s2; console.log({ effect: 6, value: v0 }); });

	export const ops = {
		p2: () => s0,
		p3: () => { s2 = 9; },
	};
	export const childOps = () => child.ops;
</script>

<Child bind:this={child} bind:a={s0} bind:b={s1} c={s2} bind:d={s2} />
