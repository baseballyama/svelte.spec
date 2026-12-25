import { render } from 'svelte/server';
import App from './App.svelte';

export async function run() {
	const context = new Map([['k', 'v']]);
	const out = [];
	for (const props of [{}, { fail: true }]) {
		try {
			render(App, { context, props }).body;
			out.push('ok');
		} catch {
			out.push('failed');
		}
		try {
			await render(App, { context, props });
			out.push('ok');
		} catch {
			out.push('failed');
		}
	}
	return out;
}
