<script>
	import { SvelteMap, SvelteSet, SvelteDate, SvelteURL, SvelteURLSearchParams } from 'svelte/reactivity';
	import { untrack } from 'svelte';

	/** @param {() => void} fn */
	function attempt(fn) {
		const result = $derived.by(() => {
			try {
				fn();
				return 'ok';
			} catch (e) {
				return /state_unsafe_mutation/.test(/** @type {Error} */ (e).message) ? 'unsafe' : String(e);
			}
		});
		return result;
	}

	const map = new SvelteMap([['a', 1]]);
	const empty = new SvelteMap();
	/** @type {string[]} */
	const calls = [];
	const results = [
		attempt(() => map.set('a', 2)),
		attempt(() => map.set('a', 1)),
		attempt(() => map.delete('x')),
		attempt(() => map.delete('a')),
		attempt(() => empty.clear()),
		JSON.stringify([...map]),
		attempt(() => untrack(() => map.set('a', 3))),
		map.get('a'),
		attempt(() => map.getOrInsertComputed('c', (k) => calls.push(k))),
		calls.length,
		map.has('c')
	];
</script>

<output>{results.join(' ')}</output>
