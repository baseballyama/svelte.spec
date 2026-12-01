<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	export const api = { hydrate, unmount, flushSync, Self };
	let count = $state(0);
</script>

<svelte:head>
	<meta name="spec-missing" content={String(count)} />
</svelte:head>
<button onclick={() => count++}>{count}</button>
