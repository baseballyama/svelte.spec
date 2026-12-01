<script>
	import Child from './Child.svelte';
</script>

<Child>
	<svelte:fragment slot="pair" let:a let:b>{a}<span>{b}</span></svelte:fragment>
</Child>
