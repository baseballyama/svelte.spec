import { render } from 'svelte/server';
import App from './App.svelte';

export async function run() {
	const error = (globalThis.__ssr18_error = new TypeError('in template'));
	const out = { error };
	try {
		render(App, { props: { value: 'error' } }).html;
	} catch (e) {
		out.sync = e;
	}
	try {
		await render(App, { props: { value: 'error' } });
	} catch (e) {
		out.awaited = e;
	}
	try {
		render(App, { props: { value: 'string' } }).head;
	} catch (e) {
		out.string = e;
	}
	out.ok = render(App, { props: { value: 'fine' } }).body;
	delete globalThis.__ssr18_error;
	return out;
}
