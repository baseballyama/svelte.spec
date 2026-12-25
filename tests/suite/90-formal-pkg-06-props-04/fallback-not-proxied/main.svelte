<script>
	import Child from './Child.svelte';

	let child;

	export const ops = {
	};
	export const childOps = () => child.ops;
</script>

<Child bind:this={child} />
