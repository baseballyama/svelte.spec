<script>
	import Child from './Child.svelte';
</script>

<Child let:x={[...rest]}>{rest.length}</Child>
