<script>
	import { untrack } from 'svelte';
	import { SvelteMap } from 'svelte/reactivity';

	const cache = new SvelteMap();

	/** @param {number} id */
	function get_async(id) {
		const model = cache.get(id);
		if (!model) {
			const promise = new Promise(async () => {
				await Promise.resolve();
				cache.set(id, id.toString());
			}).then(() => cache.get(id));
			untrack(() => {
				cache.set(id, promise);
			});
			return promise;
		}
		return model;
	}

	const value = $derived(get_async(1));
	const value2 = $derived(get_async(1));
	// both deriveds are evaluated before the map changes
	value;
	value2;
</script>

{#if value instanceof Promise}Loading{:else}{value}{/if}
