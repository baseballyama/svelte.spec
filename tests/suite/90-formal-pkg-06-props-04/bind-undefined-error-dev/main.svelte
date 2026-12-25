<script>
	import Child from './Child.svelte';

	let s0 = $state();
	let child;

	export const ops = {
	};
	export const childOps = () => child.ops;
</script>

<Child bind:this={child} bind:a={s0} />
