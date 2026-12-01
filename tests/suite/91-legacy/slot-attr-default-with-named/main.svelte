<script>
	import Child from './Child.svelte';
</script>

<Child>
	<div slot="default">x</div>
	<p slot="x">y</p>
	<svelte:fragment slot="z">z</svelte:fragment>
</Child>
