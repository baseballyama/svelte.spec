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

	const date = new SvelteDate(0);
	const results = [attempt(() => date.setTime(5)), attempt(() => date.setFullYear(2000)), date.getTime()];
</script>

<output>{results.join(' ')}</output>
