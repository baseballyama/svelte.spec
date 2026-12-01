<script>
	import { hydrate, mount, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	function t() {
		console.log('transition');
		return { duration: 0 };
	}
	export const api = { hydrate, mount, unmount, flushSync, Self };
</script>

<p in:t>hi</p>
