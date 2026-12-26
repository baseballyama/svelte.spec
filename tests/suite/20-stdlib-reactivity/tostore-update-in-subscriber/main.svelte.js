import { toStore } from 'svelte/store';

let n = $state(0);

export const log = [];
export const set = (v) => (n = v);
export const store = toStore(() => {
	log.push('get ' + n);
	return n;
});
