<script>
	import Child from './Child.svelte';

	let count = $state(0);
	let show = $state(true);
</script>

{#snippet s()}<i>{count}</i>{/snippet}

<button onclick={() => count++}>inc</button>
<button onclick={() => (show = !show)}>toggle</button>
<output>{#if show}<b>{count}</b>{/if}{#each [count] as c}<u>{c}</u>{/each}{#key count}<s>{count}</s>{/key}{@render s()}<Child value={count} /><svelte:element this="em" data-c={count}>{count}</svelte:element></output>
