import { render } from 'svelte/server';
import App from './App.svelte';
import Failing from './Failing.svelte';

// the exceptions are identified by identity (messages are not compared)
function label(e) {
	const { render, list } = globalThis.__ssr18_errors;
	if (e === render) return 'render';
	const i = list.indexOf(e);
	return i === -1 ? 'other' : 'destroy#' + i;
}

export async function run() {
	const out = [];
	for (const C of [App, Failing]) {
		globalThis.__ssr18_errors = { render: null, list: [] };
		try {
			render(C).body;
			out.push('no error');
		} catch (e) {
			out.push(label(e));
		}
		globalThis.__ssr18_errors = { render: null, list: [] };
		try {
			await render(C);
			out.push('no error');
		} catch (e) {
			out.push(label(e));
		}
	}
	delete globalThis.__ssr18_errors;
	return out;
}
