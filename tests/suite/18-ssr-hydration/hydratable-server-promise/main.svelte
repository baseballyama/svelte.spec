<script>
	import { hydratable, hydrate, unmount, flushSync, tick } from 'svelte';
	import Self from './main.svelte';
	const side = () => globalThis.__ssr18_side ?? 'server';
	const data = hydratable('data', () => {
		console.log('fn');
		return {
			a: Promise.resolve({ x: side() }),
			b: new Promise((r) => setTimeout(() => r([Promise.resolve('deep ' + side())]), 5))
		};
	});
	export { data };
	export const api = { hydrate, unmount, flushSync, tick, Self };
</script>

<p>{(await data.a).x} {await (await data.b)[0]}</p>
