<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { listen = false } = $props();
	const log = (m) => listen && console.log(m);
	export const api = { hydrate, unmount, flushSync, Self };
</script>

<svelte:window onclick={() => log('window')} />
<svelte:document onclick={() => log('document')} />
<svelte:body onclick={() => log('body')} />

<p>content</p>
