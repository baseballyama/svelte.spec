<script>
	import Child from './Child.svelte';
</script>

<Child let:x><button on:click={() => (x = 2)}>{x}</button></Child>
