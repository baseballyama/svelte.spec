import { render } from 'svelte/server';
import App from './App.svelte';

export function bodies() {
	return [render(App).body, render(App).body];
}
