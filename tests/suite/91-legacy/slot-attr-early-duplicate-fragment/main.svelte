<script>
	import Child from './Child.svelte';
</script>

<Child>
	<svelte:fragment slot="a">1</svelte:fragment>
	<p slot="a">2</p>
</Child>
