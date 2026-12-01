<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { value = '<b>a</b>' } = $props();
	export const api = { hydrate, unmount, flushSync, Self };
</script>

<div>
	<!-- svelte-ignore hydration_html_changed -->
	{@html value}
</div>
