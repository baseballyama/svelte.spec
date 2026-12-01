import { render } from 'svelte/server';
import App from './App.svelte';

export function body(options) {
	return render(App, options).body;
}
