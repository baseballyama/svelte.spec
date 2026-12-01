<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { value = '<b>a</b>' } = $props();
	let content = $state(value);
	export const api = { hydrate, unmount, flushSync, Self };
</script>

<div>{@html content}</div>
<button onclick={() => (content = '<u>c</u>')}>change</button>
