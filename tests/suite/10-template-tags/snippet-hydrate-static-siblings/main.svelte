<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let n = $state(1);
	export const api = { hydrate, unmount, flushSync, Self };
</script>

<p>x{#snippet unused()}<u>{n}</u>{/snippet}<b>y</b></p>
<button onclick={() => n++}>{n}</button>
