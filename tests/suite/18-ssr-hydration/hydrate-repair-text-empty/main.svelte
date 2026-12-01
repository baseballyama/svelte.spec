<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { a, b } = $props();
	export const api = { hydrate, unmount, flushSync, Self };
</script>

{a}<p>{a}</p><hr />{b}<p>{b}</p>
