import { getAbortSignal } from 'svelte';
import { render } from 'svelte/server';
import C0 from './C0.svelte';
import C7 from './C7.svelte';
import { V, api } from './api.js';

export { api };

export const codes = [
	() => api.read(render(C0, api.options)),
	() => api.read(render(C7, api.options)),
	() => api.call('getAbortSignal', () => getAbortSignal())
];
