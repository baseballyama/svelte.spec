<script>
	import Child from './Child.svelte';
</script>

<Child let:p={{ a, b: c }}>{a}-{c}</Child>
