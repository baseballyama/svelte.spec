<script>
	import { hydratable, hydrate, mount, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	const v = hydratable('k', () => {
		console.log('fn');
		return { side: globalThis.__ssr18_side ?? 'server' };
	});
	export function later() {
		return hydratable('k', () => {
			console.log('fn later');
			return 'later ' + (globalThis.__ssr18_side ?? 'server');
		});
	}
	export const api = { hydrate, mount, unmount, flushSync, Self };
</script>

<p>{v.side}</p>
