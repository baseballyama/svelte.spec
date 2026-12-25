<script>
	import Child from './Child.svelte';

	let s0 = $state();
	let s1 = $state(null);
	let s2 = $state(1);
	let child;

	export const ops = {
		p4: () => { s2 = undefined; },
		p6: () => { s0 = 3; },
		p7: () => { s1 = undefined; },
	};
	export const childOps = () => child.ops;
</script>

<Child bind:this={child} bind:a={s0} bind:b={s1} c={s0} bind:d={s2} />
