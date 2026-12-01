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

	const url = new SvelteURL('https://example.com/p');
	const results = [
		attempt(() => (url.pathname = '/q')),
		attempt(() => (url.href = 'https://a.test/')),
		attempt(() => url.searchParams.append('a', '1')),
		url.href
	];
</script>

<output>{results.join(' ')}</output>
