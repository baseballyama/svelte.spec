import { render } from 'svelte/server';
import App from './App.svelte';

export function result(options) {
	return render(App, options);
}
