<svelte:options runes />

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

	let n = $state(1);

	// the block expressions below contain no call, so the block effects evaluate them
	// themselves (an expression with a call could be memoized in a derived)
	const probe = {
		get if_ok() {
			return attempt(() => map.set('a', n + 1)) === 'ok';
		},
		get each_results() {
			return [attempt(() => set.add(n))];
		}
	};
</script>

{#if probe.if_ok}<p>if ok</p>{:else}<p>if threw</p>{/if}
{#each probe.each_results as result}<p>each {result}</p>{/each}
<button onclick={() => n++}>next</button>
<output>{map.get('a')} {set.size}</output>
