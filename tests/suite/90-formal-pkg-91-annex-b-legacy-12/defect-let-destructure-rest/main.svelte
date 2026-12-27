<svelte:options runes={false} />

<script>
	import Child from './Child.svelte';
</script>

<Child let:l={[a, ...r]}>{a}|{r.length}|{#each r as x}{x}{/each}</Child><Child let:l={[a, ...[, b, ...r]]}>{a}|{b}|{r.length}</Child>
