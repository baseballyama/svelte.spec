<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { value = 'a' } = $props();
	let n = $state(0);
	export const api = { hydrate, unmount, flushSync, Self };
</script>

<p>{value}</p>
<span>x {value} y</span>
<button onclick={() => n++}>{value}{n}</button>
