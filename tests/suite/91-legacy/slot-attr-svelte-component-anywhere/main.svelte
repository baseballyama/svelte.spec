<script>
	import Child from './Child.svelte';
	let name = 'dyn';
	export let depth = 0;
</script>

<svelte:component this={Child} slot="a" />
<div><svelte:component this={Child} slot={name} /></div>
{#if depth > 0}<svelte:self slot="b" />{/if}
