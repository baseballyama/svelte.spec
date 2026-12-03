<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	if (globalThis.__ssr18_fail > 0) {
		globalThis.__ssr18_fail--;
		throw new Error('user boom');
	}
	function t() {
		console.log('transition');
		return { duration: 0 };
	}
	export const api = { hydrate, unmount, flushSync, Self };
</script>

<p in:t>hi</p>
