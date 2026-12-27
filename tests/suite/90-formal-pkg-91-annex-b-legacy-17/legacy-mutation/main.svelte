<svelte:options runes={false} />

<script>
	import Child from './Child.svelte';
	let m = 0;
</script>

<Child let:o><b title={o.n}>{o.n}</b>{#if o}<i>{o.n}</i>{/if}{#each o.k as k}<u>{k}</u>{/each}{m}</Child>
