<script>
	import { SvelteMap, SvelteSet } from 'svelte/reactivity';

	const map = new SvelteMap([['a', 1]]);
	const set = new SvelteSet();

	/** @param {() => unknown} fn */
	function attempt(fn) {
		try {
			fn();
			return 'ok';
		} catch {
			return 'threw';
		}
	}

	let n = 1;

	/** @param {number} n */
	const probe = (n) => ({
		get if_ok() {
			return attempt(() => map.set('a', n + 1)) === 'ok';
		},
		get each_results() {
			return [attempt(() => set.add(n))];
		}
	});
</script>

{#if probe(n).if_ok}<p>if ok {map.get('a')}</p>{:else}<p>if threw</p>{/if}
{#each probe(n).each_results as result}<p>each {result} {set.size}</p>{/each}
<button on:click={() => n++}>next</button>
