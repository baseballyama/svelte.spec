import { render } from 'svelte/server';
import App from './App.svelte';

class Custom {}

export async function run() {
	const results = [];
	for (const value of [1, () => {}, Symbol('s'), new Custom()]) {
		try {
			const r = await render(App, { props: { value } });
			results.push(r.body);
		} catch {
			results.push('render failed');
		}
	}
	return results;
}
