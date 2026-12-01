<script>
	import { hydrate, flushSync } from 'svelte';
	import Self from './main.svelte';
	const obj = $state({});
	console.log('script');
	if (globalThis.__ssr18_svelte_error) {
		Object.defineProperty(obj, 'x', { get: () => 1 });
	}
	export const api = { hydrate, flushSync, Self };
</script>

<p>ok</p>
