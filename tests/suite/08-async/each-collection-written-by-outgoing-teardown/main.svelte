<script>
	import View from './View.svelte';
	let page = $state(0);
	let view = $state();
	const items = $derived([view === undefined ? 'none' : 'some', `x${page}`]);
</script>

<button onclick={() => (page += 1)}>next</button>

{#if page % 2}
	<View bind:view label="odd" />
{:else}
	<View bind:view label="even" />
{/if}

<ul>{#each items as item (item)}<li>{item}</li>{/each}</ul>
