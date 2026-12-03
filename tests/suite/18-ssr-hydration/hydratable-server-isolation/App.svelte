<script>
	import { hydratable } from 'svelte';
	import { store } from './store.js';
	let { x, delay } = $props();
	const v = await hydratable('k', () => {
		console.log('fn ' + x);
		return new Promise((r) => setTimeout(() => r('k_value_' + x), delay));
	});
	store.callbacks.push(() => hydratable('late', () => 1));
</script>

<p>{v}</p>
