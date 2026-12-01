<script>
	import Child from './Child.svelte';
	let c = $state();
	export function child() {
		return c;
	}
</script>

<Child bind:this={c} />
