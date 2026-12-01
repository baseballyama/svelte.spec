<script>
	import Child from './Child.svelte';
	let row = $state(1);
</script>

<Child bind:row>
	{#snippet row()}x{/snippet}
</Child>
