<script>
	import Item from './Item.svelte';
	let show = $state(false);
</script>

<button onclick={() => (show = true)}>show</button>
{#if show}<Item />{/if}
