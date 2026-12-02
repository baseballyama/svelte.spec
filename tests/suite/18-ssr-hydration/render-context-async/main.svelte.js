import { render } from 'svelte/server';
import App from './App.svelte';

export async function run() {
	const context = new Map([['given', 'G']]);
	const { body } = await render(App, { context });
	return { body, keys: [...context.keys()] };
}
