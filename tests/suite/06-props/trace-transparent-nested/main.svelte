<script>
	import { writable } from 'svelte/store';

	class Counter {
		#count = $state(0);
		get count() {
			return this.#count;
		}
		increment = () => {
			this.#count += 1;
		};
	}

	const counter = new Counter();
	const store = writable(10);

	$effect(() => {
		$inspect.trace('effect');
		const inner = (() => {
			$inspect.trace('iife');
			return counter.count + $store;
		})();
		console.log('sum', inner);
	});
</script>

<button onclick={counter.increment}>class</button>
<button onclick={() => ($store += 1)}>store</button>
