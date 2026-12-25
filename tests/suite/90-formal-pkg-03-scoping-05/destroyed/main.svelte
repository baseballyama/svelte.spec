<script>
	import { say, custom, logged, objects } from './stores.js';
	import Child from './Child.svelte';
	let shown = $state(true);
	const stores = [logged(0, 1), custom(1, { first: [8, 9], returns: 'object' })];
	const api = {};
</script>

<button onclick={() => { shown = false }}></button>
<button onclick={() => { api.read() }}></button>
<button onclick={() => { api.write(6); api.read() }}></button>
<button onclick={() => { api.write(7) }}></button>

{#if shown}<Child {stores} {api} />{/if}
