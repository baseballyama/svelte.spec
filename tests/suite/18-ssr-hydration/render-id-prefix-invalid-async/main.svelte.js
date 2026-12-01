import { render } from 'svelte/server';
import App from './App.svelte';

export function sync_body() {
	return render(App, { idPrefix: 'my--app' }).body;
}

export async function async_body() {
	return (await render(App, { idPrefix: 'my--app' })).body;
}

export function valid_body() {
	return render(App, { idPrefix: 'my-app' }).body;
}
