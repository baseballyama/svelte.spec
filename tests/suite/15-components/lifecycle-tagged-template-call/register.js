import { onMount, onDestroy } from 'svelte';

export function register(strings, name) {
	onMount(() => {
		console.log(`mount ${name}`);
		return () => console.log(`cleanup ${name}`);
	});
	onDestroy(() => console.log(`destroy ${name}`));
}
