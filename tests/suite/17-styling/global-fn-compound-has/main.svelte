<script>
	import Child from './Child.svelte';
</script>

<Child><p>own</p></Child>
<Child><Child /></Child>

<style>
	:global(.x):has(p) { color: red; }
</style>
