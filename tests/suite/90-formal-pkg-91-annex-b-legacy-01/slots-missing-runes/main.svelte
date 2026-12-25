<script>
	import Child from './Child.svelte';
</script>

<Child let:x let:z>{x}[{z}]</Child>
