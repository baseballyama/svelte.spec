import { onMount, onDestroy } from 'svelte';

export function useLogger(name) {
	onMount(() => console.log(`${name} mounted`));
	onDestroy(() => console.log(`${name} destroyed`));
}
