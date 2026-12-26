<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';

	let { value = 'a' } = $props();
	export const api = { hydrate, unmount, flushSync, Self };
</script>

<p>{value}</p>
