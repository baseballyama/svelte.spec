import { writable } from 'svelte/store';

const s = writable(0);

export function get() {
	return $s;
}
