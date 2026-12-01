import { render } from 'svelte/server';
import App from './App.svelte';
import { store } from './store.js';

export async function run() {
	const [a, b] = await Promise.all([render(App, { props: { x: 'A', delay: 20 } }), render(App, { props: { x: 'B', delay: 5 } })]);
	return [a.body, b.body];
}

export function call_later() {
	store.callbacks[0]();
}
