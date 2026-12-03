<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { browser = false } = $props();
	export const api = { hydrate, unmount, flushSync, Self };
</script>

<!-- svelte-ignore hydration_attribute_changed -->
<img src={browser ? 'a.png' : 'b.png'} alt="" />
