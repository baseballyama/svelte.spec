<script>
	import Child from './Child.svelte';
	import Other from './Other.svelte';
</script>

<Child><div slot="default">x</div><Other slot="x" /></Child>
