<script>
	import Child from './Child.svelte';
	let name = 'a';
</script>

<Child><Child slot={name} /></Child>
