<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { v } = $props();
	const attrs = $derived({ 'data-s': v ? undefined : '' });
	export const api = { hydrate, unmount, flushSync, Self };
</script>

<div class={v} {...attrs}></div>
<input value={v} />
<input type="checkbox" checked={!!v} />
