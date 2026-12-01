<script>
	import Item from './Item.svelte';
	let show = $state(true);
</script>

<button onclick={() => (show = !show)}>toggle</button>
{#if show}<Item />{/if}
