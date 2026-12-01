<script>
	import Child from './Child.svelte';
</script>

<div><Child /></div>
<Child />

<style>
div :global(strong) { color: red; }
</style>
