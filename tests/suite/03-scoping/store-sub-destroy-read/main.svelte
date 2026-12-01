<script>
	import { writable } from 'svelte/store';
	import Test from './Test.svelte';
	const store = writable(0);
	let show = $state(true);
</script>

<button onclick={() => (show = false)}>hide</button>
{#if show}<Test {store} />{/if}
