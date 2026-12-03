<script>
	import Child from './Child.svelte';
	let n = 1;
</script>

<Child><svelte:fragment slot="a" class="x">x</svelte:fragment></Child>
