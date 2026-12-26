import { render } from 'svelte/server';
import App from './App.svelte';

export async function run() {
	const found = [];
	const { body } = await render(App, { props: { found } });
	return { body, found };
}
