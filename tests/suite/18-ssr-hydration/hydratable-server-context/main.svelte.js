import { hydratable } from 'svelte';
import { render } from 'svelte/server';
import App from './App.svelte';

export function outside() {
	return hydratable('k', () => 1);
}

export function sync_render() {
	return render(App).body;
}
