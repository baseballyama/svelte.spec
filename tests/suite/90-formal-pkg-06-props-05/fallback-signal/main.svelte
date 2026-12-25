<script>
	import Child from './Child.svelte';

	let s0 = $state();
	let child;

	export const ops = {
		p8: () => { s0 = 3; },
		p14: () => { s0 = undefined; },
	};
	export const childOps = () => child.ops;
</script>

<Child bind:this={child} a={s0} b={s0} />
