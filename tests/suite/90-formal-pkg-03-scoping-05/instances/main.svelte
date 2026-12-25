<script>
	import { say, custom, logged, objects } from './stores.js';
	import Child from './Child.svelte';
	let shown = $state(true);
	const store = logged(0, 1);
</script>

<button onclick={() => { store.set(2) }}></button>
<button onclick={() => { shown = false }}></button>
<button onclick={() => { store.set(3) }}></button>

{#if shown}<Child {store} />{/if}
<Child {store} />
