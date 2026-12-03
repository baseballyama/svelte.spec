<script>
	import { SvelteMap, SvelteSet, SvelteDate, SvelteURL, SvelteURLSearchParams } from 'svelte/reactivity';
	import { untrack } from 'svelte';

	/** @param {() => void} fn */
	function attempt(fn) {
		const result = $derived.by(() => {
			try {
				fn();
				return 'ok';
			} catch {
				// any error: the code is checked by unsafe-mutation-code-set
				return 'unsafe';
			}
		});
		return result;
	}

	const set = new SvelteSet([1]);
	const empty = new SvelteSet();
	const results = [
		attempt(() => set.add(2)),
		attempt(() => set.add(1)),
		attempt(() => set.delete(9)),
		attempt(() => new SvelteSet().clear()),
		attempt(() => empty.clear()),
		JSON.stringify([...set])
	];
</script>

<output>{results.join(' ')}</output>
