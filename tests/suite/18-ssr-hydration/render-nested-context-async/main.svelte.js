import { render } from 'svelte/server';
import App from './App.svelte';

export async function run() {
	return (await render(App, { context: new Map([['given', 'G']]) })).body;
}
