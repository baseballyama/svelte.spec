<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { label = 'L' } = $props();
	let count = $state(0);
	export const api = { hydrate, unmount, flushSync, Self };
	export function hello() {
		return 'hi ' + label;
	}
</script>

<p class="a">{label}</p>
<button onclick={() => count++}>{count}</button>
