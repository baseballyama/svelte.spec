import { render } from 'svelte/server';
import App from './App.svelte';

export async function run() {
	return { result: await render(App) };
}

export async function read_html() {
	return (await render(App)).html;
}
