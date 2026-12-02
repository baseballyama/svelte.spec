<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	export let name = 'world';
	let count = 0;
	$: double = count * 2;
	export function get() {
		return name + ' ' + count;
	}
	export const api = { hydrate, unmount, flushSync, Self };
</script>

<h1>Hello {name}!</h1>
<button on:click={() => count++}>{count} {double}</button>
