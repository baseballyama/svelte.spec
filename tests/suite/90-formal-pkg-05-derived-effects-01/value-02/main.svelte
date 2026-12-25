<script>
	import Child from './Child.svelte';
	let child = $state.raw();
	export function get() {
		return child;
	}
</script>

<Child bind:this={child} />
