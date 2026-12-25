<script>
	import Child from './Child.svelte';

	let s0 = $state(1);
	let s1 = $state();
	let child;

	export const ops = {
		p2: () => { s0 = 2; },
		p5: () => { s0 = undefined; },
	};
	export const childOps = () => child.ops;
</script>

<Child bind:this={child} b={s1} c={s0} d={s0} />
