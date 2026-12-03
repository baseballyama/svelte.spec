<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { label = 'L' } = $props();
	let count = $state(0);
	export const api = { hydrate, unmount, flushSync, Self };
	let el;
	export function paragraph() {
		return el;
	}
	export function hello() {
		return 'hi ' + label;
	}
</script>

<p class="a" bind:this={el}>{label}</p>
<button onclick={() => count++}>{count}</button>
