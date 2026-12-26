import { render } from 'svelte/server';
import App from './C0.svelte';
import { api, inputs } from './api.svelte.js';

export { api };

export let html = null;

export function mount() {
	render(App).then((r) => { html = r.body; }, api.error);
}

export function input(i) {
	const [[name, args]] = Object.entries(i);
	inputs[name](args);
}
