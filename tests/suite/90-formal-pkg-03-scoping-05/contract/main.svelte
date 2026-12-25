<script>
	import { say, custom, logged, objects } from './stores.js';
	import Child from './Child.svelte';
	let shown = $state(true);
	const stores = [custom(0, { init: 1 }), custom(1, { init: 2, returns: 'object' }), custom(2, { init: 3, returns: 'both' })];
</script>

<button onclick={() => { shown = false }}></button>

{#if shown}<Child {stores} />{/if}
