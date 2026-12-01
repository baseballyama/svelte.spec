<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { fail = 0 } = $props();
	if (globalThis.__ssr18_fail > 0) {
		globalThis.__ssr18_fail--;
		throw new Error('user boom');
	}
	console.log('script');
	export const api = { hydrate, unmount, flushSync, Self };
</script>

<p>ok</p>
