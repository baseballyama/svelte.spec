import { render } from 'svelte/server';
import C0 from './C0.svelte';
import C6 from './C6.svelte';
import { V, api } from './api.js';

export { api };

export const codes = [
	() => api.read(render(C0, api.options)),
	() => api.read(render(C6, api.options))
];
