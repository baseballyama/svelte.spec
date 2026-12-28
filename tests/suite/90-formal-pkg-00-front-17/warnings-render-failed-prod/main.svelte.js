import { render } from 'svelte/server';
import App from './App.svelte';

export async function all() {
	try {
		await render(App);
	} catch (e) {
		return e.message;
	}
}
