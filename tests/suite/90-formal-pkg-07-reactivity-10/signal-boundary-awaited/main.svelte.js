import { getAbortSignal } from 'svelte';
import { render } from 'svelte/server';
import C0 from './C0.svelte';
import C4 from './C4.svelte';
import { V, api } from './api.js';

export { api };

export const codes = [
	() => api.start(render(C0, api.options)),
	() => api.start(render(C4, api.options)),
	() => api.call('getAbortSignal', () => getAbortSignal()),
	() => api.call('getAbortSignal', () => getAbortSignal())
];
