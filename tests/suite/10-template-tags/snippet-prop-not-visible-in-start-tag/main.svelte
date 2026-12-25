<script>
	import Child from './Child.svelte';

	const header = 'Title';
</script>

<Child title={header}>
	{#snippet header()}<b>snippet</b>{/snippet}
</Child>
