<script>
	import Child from './Child.svelte';

	$effect(() => {
		console.log('parent');
	});
</script>

{#if true}<Child />{/if}
<p>{await Promise.resolve(1)}</p>
