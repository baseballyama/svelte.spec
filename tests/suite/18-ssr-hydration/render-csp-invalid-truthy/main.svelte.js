import { render } from 'svelte/server';
import App from './App.svelte';

export function call(csp) {
	try {
		render(App, { csp });
		return 'ok';
	} catch (e) {
		return e;
	}
}
