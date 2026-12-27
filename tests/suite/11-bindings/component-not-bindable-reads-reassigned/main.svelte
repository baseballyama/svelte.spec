<script>
	import Child from './Child.svelte';

	let s = $state(1);
	let plain = 0;
	let child;

	export const reads = () => child.reads();
	export const change = () => (s = 2);
</script>

<Child bind:this={child} bind:x={() => [s, ++plain].join(), () => {}} bind:y={() => [s, ++plain].join(), () => {}} />
