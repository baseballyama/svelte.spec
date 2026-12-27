<script>
	import Child from './Child.svelte';
	let object = $state({ count: 0, inner: { n: 1 } });
	let child;
	export const op = (i) => child.op(i);
</script>

<Child bind:this={child} object={object} />
