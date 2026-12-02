import { render } from 'svelte/server';
import App from './App.svelte';

export function run(idPrefix) {
	try {
		render(App, { idPrefix }).body;
		return 'ok';
	} catch (e) {
		return e;
	}
}
