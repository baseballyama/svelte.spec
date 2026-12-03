<script>
	import { SvelteMap } from 'svelte/reactivity';

	const map = new SvelteMap([['a', 1]]);
	let n = $state(1);

	/** @param {number} value */
	async function write(value) {
		let result;
		try {
			// runs synchronously, while the async derived is evaluated, before its first await
			map.set('a', value);
			result = 'ok';
		} catch {
			result = 'threw';
		}
		await Promise.resolve();
		// runs after the await, when the async derived is no longer the active reaction
		map.set('b', value);
		return result;
	}

	const written = $derived(await write(n + 1));
</script>

<button onclick={() => n++}>next</button>
<output>{written} {map.get('a')} {map.get('b')}</output>
