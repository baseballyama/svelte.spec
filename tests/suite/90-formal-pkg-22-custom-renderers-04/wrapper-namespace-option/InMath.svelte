<svelte:options customRenderer="./a.js" namespace="mathml" />
<script>
	import Child from './Child.svelte';
</script>
<Child --d="1" /><mrow><Child --e="1" /></mrow>
