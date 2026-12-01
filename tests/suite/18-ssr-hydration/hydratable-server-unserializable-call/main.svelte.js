import { render } from 'svelte/server';
import App from './App.svelte';

export async function run() {
	const r = await render(App, { transformError: () => 'T' });
	return r.body;
}

