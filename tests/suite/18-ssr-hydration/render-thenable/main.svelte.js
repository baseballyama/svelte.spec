import { render } from 'svelte/server';
import App from './App.svelte';

export async function run() {
	const sync = render(App, { props: { name: 'world' } });
	const awaited = await render(App, { props: { name: 'world' } });
	return { sync: { head: sync.head, body: sync.body, html: sync.html }, awaited };
}
