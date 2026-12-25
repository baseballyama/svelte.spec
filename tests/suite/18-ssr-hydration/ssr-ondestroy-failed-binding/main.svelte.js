import { render } from 'svelte/server';
import App from './App.svelte';

export function run() {
	try {
		render(App).body;
		return 'ok';
	} catch {
		return 'failed';
	}
}
