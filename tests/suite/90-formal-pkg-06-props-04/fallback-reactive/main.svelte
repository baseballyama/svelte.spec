<script>
	import Child from './Child.svelte';

	let s0 = $state();
	let child;

	export const ops = {
		p4: () => { s0 = 9; },
		p7: () => { s0 = undefined; },
	};
	export const childOps = () => child.ops;
</script>

<Child bind:this={child} a={s0} b={s0} />
