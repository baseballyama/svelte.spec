<script>
	import { setContext } from 'svelte';
	import Item from './Item.svelte';

	let items = $state({});
	let show = $state(true);

	setContext('container', {
		register: (id) => (items[id] = true),
		unregister: (id) => delete items[id]
	});
</script>

<button onclick={() => (show = !show)}>toggle</button>
{#if show}<Item />{/if}
<p>[{Object.keys(items).join(',')}]</p>
