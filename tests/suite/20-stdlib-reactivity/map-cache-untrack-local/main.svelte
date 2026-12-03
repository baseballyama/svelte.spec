<script module>
	import { untrack } from 'svelte';
	import { SvelteMap } from 'svelte/reactivity';

	class Foo {
		id;
		updateTime = $state(0);

		/** @param {number} id */
		constructor(id) {
			this.id = id;
			this.updateTime = id;
		}
	}

	class Store {
		cache = new SvelteMap();
		ids = $state([1, 2, 3]);

		/** @param {number} id */
		getOrDefault(id) {
			let ret = this.cache.get(id);
			if (ret) return ret;
			ret = untrack(() => {
				const foo = new Foo(id);
				this.cache.set(id, foo);
				return foo;
			});
			this.cache.get(id);
			return ret;
		}

		get values() {
			return this.ids.map((id) => this.getOrDefault(id)).sort((a, b) => b.updateTime - a.updateTime);
		}
	}

</script>

<script>
	// one store per instance: module-level state would be shared between the modes of the test
	const store = new Store();
	const ids = $derived.by(() => store.values.map((foo) => foo.id).join(','));
</script>

<p>{ids}</p>
<button onclick={() => store.ids.push(4)}>add</button>
<button onclick={() => (store.cache.get(1).updateTime = 10)}>touch</button>
