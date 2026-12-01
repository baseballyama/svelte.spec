<svelte:options customElement="ce-t-css-child" />

<script>
	import { onMount } from 'svelte';
	import Inner from './Inner.svelte';
	import Deferred from './Deferred.svelte';

	let items = $state([]);
	onMount(() => {
		items = ['x'];
	});
</script>

<Inner label="direct" />
{#each items as item}<Deferred label={item} />{/each}
