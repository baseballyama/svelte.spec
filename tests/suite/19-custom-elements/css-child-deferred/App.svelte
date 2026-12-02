<svelte:options customElement="ce-t-css-child-deferred" />

<script>
	import { onMount } from 'svelte';
	import Child from './Child.svelte';

	let items = $state([]);

	onMount(() => {
		items = [1];
	});
</script>

{#each items as item (item)}<Child />{/each}
