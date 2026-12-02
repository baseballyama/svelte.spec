<script>
	import Child from './Child.svelte';

	let bound = $state();
</script>

<Child bind:count={bound} />
