<script>
	import Child from './Child.svelte';
</script>

<Child let:p={{ a, z }}>{a}[{z}]</Child>
