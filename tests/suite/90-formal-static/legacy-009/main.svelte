<script>
	import Child from './Child.svelte';
	let n = 1;
</script>

<Child><svelte:fragment slot="a">x</svelte:fragment></Child>
