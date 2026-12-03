<script>
	import { get } from 'svelte/store';
	import { logged } from './store.js';
	import Test from './Test.svelte';
	const store = logged(0);
	let show = $state(true);
	/** @type {{ read: () => any, write: (v: any) => any }} */
	let api;
</script>

<button onclick={() => (show = false)}>hide</button>
<button
	onclick={() => {
		store.set(5);
		console.log('read', api.read());
		api.write(7);
		console.log('get', get(store), 'read', api.read());
	}}>after</button
>
{#if show}<Test {store} expose={(a) => (api = a)} />{/if}
