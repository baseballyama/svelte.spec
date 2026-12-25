<svelte:options customRenderer="./a.js" namespace="svg" />
<script>
	import Child from './Child.svelte';
</script>
<Child --a="1" /><g><Child --b="1" /></g><foreignObject><Child --c="1" /></foreignObject>
