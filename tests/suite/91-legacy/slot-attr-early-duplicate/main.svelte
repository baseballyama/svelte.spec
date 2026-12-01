<script>
	import Child from './Child.svelte';
</script>

<Child><p slot="a">x</p><svelte:fragment slot="a">y</svelte:fragment></Child>
