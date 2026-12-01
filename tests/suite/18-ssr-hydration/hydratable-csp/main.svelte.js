import { render } from 'svelte/server';
import App from './App.svelte';

export async function run(csp) {
	const r = await render(App, csp ? { csp } : {});
	return { head: r.head, hashes: r.hashes };
}
