<svelte:options customRenderer={null} />
<script>
	import Child from './Child.svelte';
	let { f } = $props();
</script>
<div />
<box />
{#if f}<span />{/if}
<b><custom-el /></b>
