<script module>
	import { getContext, setContext, hasContext, getAllContexts, createContext } from 'svelte';

	const [get, set, has] = createContext();

	/** @param {() => unknown} fn */
	function code(fn) {
		try {
			fn();
			return 'no error';
		} catch (e) {
			return e.message.includes('lifecycle_outside_component') ? 'lifecycle_outside_component' : 'other';
		}
	}

	const results = [
		code(() => getContext('k')),
		code(() => setContext('k', 1)),
		code(() => hasContext('k')),
		code(() => getAllContexts()),
		code(() => get()),
		code(() => set(1)),
		code(() => has())
	];
</script>

{#each results as result}<p>{result}</p>{/each}
