<script>
	import Child from './Child.svelte';
</script>

<Child let:x><button on:click={() => x++}>{x}</button></Child>
