<script>
	import Child from './Child.svelte';

	let child;

	export const ops = () => ({ ...child.ops, ...child.inner?.() });
	export const now = () => child.now() ?? 'undefined';
</script>

<Child bind:this={child} value={undefined} />
