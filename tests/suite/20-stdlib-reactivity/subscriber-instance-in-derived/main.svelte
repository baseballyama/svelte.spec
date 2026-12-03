<script>
	import { createSubscriber } from 'svelte/reactivity';

	class MyStore {
		#subscribe;
		#data = $state([1, 2]);

		/** @param {{ id: number }} options */
		constructor(options) {
			const id = options.id;
			this.#subscribe = createSubscriber(() => {
				console.log(`start ${id}`);
				return () => console.log(`stop ${id}`);
			});
		}

		get data() {
			this.#subscribe();
			return this.#data;
		}
	}

	let options = $state({ id: 0 });
	const store = $derived(new MyStore(options));
</script>

<button onclick={() => (options.id += 1)}>+</button>
{#each store.data as item}<span>{item}</span>{/each}
