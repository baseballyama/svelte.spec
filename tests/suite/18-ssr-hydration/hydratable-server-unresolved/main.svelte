<script>
	import { hydratable, hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	const data = hydratable('late', () => {
		console.log('fn');
		return new Promise((r) => setTimeout(() => r('done ' + (globalThis.__ssr18_side ?? 'server')), 10));
	});
	export { data };
	export const api = { hydrate, unmount, flushSync, Self };
</script>

<p>x</p>
