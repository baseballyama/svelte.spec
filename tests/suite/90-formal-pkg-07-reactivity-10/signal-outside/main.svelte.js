import { untrack, getAbortSignal } from 'svelte';
import { render } from 'svelte/server';
import C0 from './C0.svelte';
import C1 from './C1.svelte';
import { V, api } from './api.js';

export { api };

export const codes = [
	() => (api.call('getAbortSignal', () => getAbortSignal()), api.call('getAbortSignal', () => getAbortSignal()), api.call('untrack', () => untrack(() => api.call('getAbortSignal', () => getAbortSignal())))),
	() => (api.read(render(C0, api.options)), api.call('getAbortSignal', () => getAbortSignal())),
	() => (api.attempt(() => api.read(render(C1, api.options)), (e) => ((V[0] = e), api.call('getAbortSignal', () => getAbortSignal()))), api.call('getAbortSignal', () => getAbortSignal())),
	() => api.call('getAbortSignal', () => getAbortSignal())
];
