import { render } from 'svelte/server';
import App from './App.svelte';

export function call(csp) {
	render(App, { csp });
}
