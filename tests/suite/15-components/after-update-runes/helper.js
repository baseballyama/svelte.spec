import { afterUpdate } from 'svelte';

export function register() {
	afterUpdate(() => {});
}
