<script>
	import Child from './Child.svelte';
</script>

<Child let:x={other}>{other}{other}</Child>
