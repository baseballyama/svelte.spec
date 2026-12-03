<script>
	import { get } from 'svelte/store';
	import { logged } from './store.js';
	import Test from './Test.svelte';
	const store = logged(0);
	let show = $state(true);
</script>

<button onclick={() => (show = false)}>hide</button>
<button onclick={() => console.log('get', get(store))}>get</button>
{#if show}<Test {store} />{/if}
