<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	import Child from './Child.svelte';
	let count = $state(0);
	let el;
	export function paragraph() {
		return el;
	}
	export const api = { hydrate, unmount, flushSync, Self };
</script>

<p bind:this={el}>before</p>
{#if true}
	<Child />
{/if}
<button onclick={() => count++}>{count}</button>
