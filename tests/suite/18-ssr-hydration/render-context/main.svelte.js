import { render } from 'svelte/server';
import App from './App.svelte';

export function run() {
	const context = new Map([['a', 'A'], ['b', 'B']]);
	const { body } = render(App, { context });
	return { body, keys: [...context.keys()] };
}
