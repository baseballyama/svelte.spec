<script>
	import Child from './Child.svelte';
</script>

<Child><svelte:fragment slot="a" class="ignored">x</svelte:fragment></Child>
