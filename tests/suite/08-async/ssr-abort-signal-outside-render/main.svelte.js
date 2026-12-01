import { getAbortSignal } from 'svelte';

export function signal() {
	return getAbortSignal();
}
