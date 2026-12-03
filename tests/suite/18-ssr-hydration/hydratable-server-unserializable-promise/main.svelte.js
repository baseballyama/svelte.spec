import { render } from 'svelte/server';
import App from './App.svelte';

export function run() {
	return render(App);
}
