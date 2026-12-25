<script>
	import Child from './Child.svelte';
	import imported from './Child.svelte';
</script>

<Child bind:imported={imported} />
