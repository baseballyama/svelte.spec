import { render } from 'svelte/server';
import App from './App.svelte';

export function run() {
	return render(App, { transformError: (error) => ({ message: error.message }) }).body;
}
