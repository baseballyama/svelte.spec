import { writable } from 'svelte/store';

const C = writable(1);
export const c = class $C {};
