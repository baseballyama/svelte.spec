<script>
	import { writable, fromStore } from 'svelte/store';

	const store = writable('previous');
	const text = $derived(fromStore(store).current + ' message');

	text; // read the derived outside a reaction first
</script>

<p>{$store}</p>
<p>{text}</p>
<button onclick={() => store.set('new')}>change</button>
