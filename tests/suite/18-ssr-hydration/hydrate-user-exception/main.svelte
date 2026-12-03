<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { fail = 0 } = $props();
	if (globalThis.__ssr18_fail > 0) {
		globalThis.__ssr18_fail--;
		throw (globalThis.__ssr18_error = new Error('user boom'));
	}
	console.log('script');
	let el;
	export function paragraph() {
		return el;
	}
	export const api = { hydrate, unmount, flushSync, Self };
</script>

<p bind:this={el}>ok</p>
