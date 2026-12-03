<script>
	import Child from './Child.svelte';
	let n = 1;
</script>

<Child><svelte:fragment slot="a" on:click={() => {}}>x</svelte:fragment></Child>
