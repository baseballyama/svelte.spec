import { fromStore, writable } from 'svelte/store';

export const store = writable(1);
const bridge = fromStore(store);

let on = $state(true);
const a = $derived(bridge.current);
const b = $derived(on ? a : 'none');

export const read = () => [a, b];
export const off = () => (on = false);
