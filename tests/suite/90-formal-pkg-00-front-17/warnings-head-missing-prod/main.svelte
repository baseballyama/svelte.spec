<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	export const api = { hydrate, unmount, flushSync, Self };
</script>

<svelte:head>
	<meta name="front-17-missing" content="0" />
</svelte:head>
<p>text</p>
