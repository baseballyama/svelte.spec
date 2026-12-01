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

	const params = new SvelteURLSearchParams('a=1');
	const results = [
		attempt(() => params.append('b', '2')),
		attempt(() => params.set('a', '1')),
		attempt(() => params.delete('x')),
		attempt(() => params.sort()),
		params.toString()
	];
</script>

<output>{results.join(' ')}</output>
