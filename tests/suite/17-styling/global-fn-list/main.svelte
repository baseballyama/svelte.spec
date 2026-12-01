<script>
	import Child from './Child.svelte';
</script>

<Child />

<style>
:global(.child, .other) { color: red; }
</style>
