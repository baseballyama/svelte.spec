<script>
	import Child from './Child.svelte';
</script>

<Child><svelte:element this={'p'} slot="default">x</svelte:element></Child>
