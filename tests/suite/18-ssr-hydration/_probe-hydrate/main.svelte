<script>
	import { hydrate, mount, unmount, flushSync, getContext, createEventDispatcher } from 'svelte';
	import Self from './main.svelte';
	let { label = 'L', mode = '' } = $props();
	if (mode === 'user' && typeof window !== 'undefined' && globalThis.__probe_client) throw new Error('user boom');
	if (mode === 'svelte' && globalThis.__probe_client) { const a = $derived.by(() => { count = 1; return 1; }); a; }
	let count = $state(0);
	export const api = { hydrate, mount, unmount, flushSync, Self };
	export function hello() { return 'hi ' + label; }
</script>
<p class="a">{label}</p>
<button onclick={() => count++}>{count}</button>
