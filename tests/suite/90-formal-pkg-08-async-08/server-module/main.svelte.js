import { render } from 'svelte/server';
import App from './C0.svelte';
import { api, inputs } from './api.svelte.js';

export { api };

const modules = {
	50: () => import('./module50.svelte.js')
};

export let html = null;

export function mount() {
	render(App).then((r) => { html = r.body; }, api.error);
}

export function input(i) {
	if ('module' in i) return void modules[i.module]().catch(api.rejected);
	const [[name, args]] = Object.entries(i);
	inputs[name](args);
}
