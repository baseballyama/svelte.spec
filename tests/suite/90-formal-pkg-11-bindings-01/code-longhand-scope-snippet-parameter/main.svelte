<script>
	import Child from './Child.svelte';
</script>

{#snippet s(parameter)}<Child bind:parameter={parameter} />{/snippet}
