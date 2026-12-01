<script>
	import { hydrate, unmount, flushSync, tick } from 'svelte';
	import Self from './main.svelte';
	import Inner from './Inner.svelte';
	export const api = { hydrate, unmount, flushSync, tick, Self };
</script>

<Inner />
