import { render } from 'svelte/server';
import App from './App.svelte';
import Failing from './Failing.svelte';

export async function run() {
	const out = [];
	for (const C of [App, Failing]) {
		try {
			await render(C);
			out.push('no error');
		} catch (e) {
			out.push(e.message);
		}
	}
	return out;
}
