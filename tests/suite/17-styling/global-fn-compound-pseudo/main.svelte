<script>
	import Child from './Child.svelte';
</script>

<div><Child /></div>

<style>
	:global(.y):first-child { color: blue; }
</style>
