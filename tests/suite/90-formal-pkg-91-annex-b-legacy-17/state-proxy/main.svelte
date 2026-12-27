<svelte:options runes={true} />

<script>
	import Old from './Old.svelte';
	import Child from './Child.svelte';
	let m = $state(0);
</script>

<Child let:o><b title={o.n}>{o.n}</b>{#if o}<i>{o.n}</i>{/if}{#each o.k as k}<u>{k}</u>{/each}{m}</Child><Old />
