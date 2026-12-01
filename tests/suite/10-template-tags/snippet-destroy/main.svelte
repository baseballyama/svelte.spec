<script>
	import Logger from './Logger.svelte';
	let show = $state(true);
</script>

{#snippet s()}<b>x</b><Logger />{/snippet}

<button onclick={() => (show = false)}>hide</button>
{#if show}{@render s()}{/if}
