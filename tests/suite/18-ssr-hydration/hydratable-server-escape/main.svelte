<script>
	import { hydratable, hydrate, unmount, flushSync, tick } from 'svelte';
	import Self from './main.svelte';
	import { evil } from './evil.js';
	const v = hydratable(evil, () => {
		console.log('fn');
		return { [evil]: evil, p: Promise.resolve(evil) };
	});
	export { v };
	export const api = { hydrate, unmount, flushSync, tick, Self };
</script>

<p>{(await v.p).length}</p>
