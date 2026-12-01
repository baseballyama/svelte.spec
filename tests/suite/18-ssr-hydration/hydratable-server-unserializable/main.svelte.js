import { render } from 'svelte/server';
import App from './App.svelte';

class Custom {}

export async function run() {
	const results = [];
	for (const value of [1, () => {}, Symbol('s'), new Custom()]) {
		try {
			await render(App, { props: { value } });
			results.push('ok');
		} catch {
			results.push('failed');
		}
	}
	return results;
}
