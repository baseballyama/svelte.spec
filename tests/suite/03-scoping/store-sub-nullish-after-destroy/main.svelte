<script>
	import { writable } from 'svelte/store';
	import Child from './Child.svelte';

	const store = writable(3);
	let show = $state(true);
	let api;
</script>

<button onclick={() => (show = false)}>hide</button>
<button
	onclick={() => {
		console.log(api.read());
		api.clear();
		console.log(api.read());
	}}>read</button>
{#if show}<Child {store} expose={(value) => (api = value)} />{/if}
