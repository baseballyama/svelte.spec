import { render } from 'svelte/server';
import App from './App.svelte';
import Plain from './Plain.svelte';

export async function run() {
	return { result: await render(App) };
}

export async function read_html() {
	return (await render(App)).html;
}

export async function run_sync_html() {
	const r = render(Plain);
	return { html: r.html, body: r.body };
}

export async function run_hash() {
	const r = await render(Plain, { csp: { hash: true } });
	return { head: r.head, hashes: r.hashes };
}
