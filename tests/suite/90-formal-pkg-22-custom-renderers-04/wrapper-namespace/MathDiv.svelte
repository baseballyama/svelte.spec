<svelte:options customRenderer="./a.js" />
<script>
	import Child from './Child.svelte';
</script>
<Child --h="1" /><Child --i="2" />
