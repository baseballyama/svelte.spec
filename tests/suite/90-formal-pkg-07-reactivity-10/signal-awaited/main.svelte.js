import { getAbortSignal } from 'svelte';
import { render } from 'svelte/server';
import C0 from './C0.svelte';
import C2 from './C2.svelte';
import C4 from './C4.svelte';
import C5 from './C5.svelte';
import { V, api } from './api.js';

export { api };

export const codes = [
	() => api.start(render(C0, api.options)),
	() => api.start(render(C2, api.options)),
	() => (api.call('getAbortSignal', () => getAbortSignal()), api.read(render(C4, api.options))),
	() => api.call('getAbortSignal', () => getAbortSignal()),
	() => api.start(render(C5, api.options)),
	() => api.call('getAbortSignal', () => getAbortSignal())
];
