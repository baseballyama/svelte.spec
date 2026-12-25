<script>
	import Child from './Child.svelte';
</script>

<Child let:p={{ 'a-b': c }}>{c}</Child>
