<script>
	import Child from './Child.svelte';

	let s0 = $state();
	let s1 = $state(1);
	let child;

	export const ops = {
		p2: () => { s1 = 2; },
		p6: () => { s0 = 5; },
		p8: () => { s0 = undefined; },
	};
	export const childOps = () => child.ops;
</script>

<Child bind:this={child} a={s0} b={s1} />
