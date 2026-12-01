<script>
	import Child from './Child.svelte';
	let tag = 'div';
</script>

<Child>
	<svelte:fragment slot="a">
		{@const x = 1}
		{x}
	</svelte:fragment>
	<svelte:element this={tag} slot="b">
		{@const y = 2}
		{y}
	</svelte:element>
</Child>
