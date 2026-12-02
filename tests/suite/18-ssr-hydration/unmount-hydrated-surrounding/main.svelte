<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { show = true } = $props();
	export const api = { hydrate, unmount, flushSync, Self };
</script>

{#if show}
	<p>a</p>
{/if}
<span>b</span>
