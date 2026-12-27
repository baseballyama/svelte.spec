import { getAbortSignal } from 'svelte';
import { render } from 'svelte/server';
import C0 from './C0.svelte';
import C1 from './C1.svelte';
import C5 from './C5.svelte';
import { V, api } from './api.js';

export { api };

export const codes = [
	() => api.read(render(C0, api.options)),
	() => api.read(render(C1, api.options)),
	() => api.start(render(C5, api.options)),
	() => api.call('getAbortSignal', () => getAbortSignal()),
	() => api.call('getAbortSignal', () => getAbortSignal())
];
