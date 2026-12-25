import { render } from 'svelte/server';
import App from './App.svelte';

export async function run() {
	try {
		await render(App);
		return 'ok';
	} catch (e) {
		return e.message;
	}
}
