<script>
	import { writable, fromStore } from 'svelte/store';

	const store = writable(0);
	const state_from_store = fromStore(store);

	const derived_value = $derived.by(() => (state_from_store.current > 2 ? state_from_store.current : 2));

	function increment() {
		$store += 1;
	}
</script>

<p>{state_from_store.current}</p>
<button onclick={increment}>increment</button>
{#if derived_value > 2}<span>exceeded</span>{/if}
