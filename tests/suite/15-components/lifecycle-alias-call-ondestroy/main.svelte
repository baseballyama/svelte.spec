<script>
	import { onMount } from 'svelte';
	import Child from './Child.svelte';
	let show = $state(true);
	onMount(() => console.log('parent mount'));
</script>

<button onclick={() => (show = false)}>hide</button>
{#if show}<Child />{/if}
