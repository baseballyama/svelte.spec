<script>
	import { writable } from 'svelte/store';
	import Child from './Child.svelte';

	const store = writable(1);
	let show = $state(true);

	function hide() {
		store.set(2);
		show = false;
	}
</script>

<button onclick={hide}>hide</button>
{#if show}<Child {store} />{/if}
