import { render } from 'svelte/server';
import App from './App.svelte';

export function hashes() {
	return render(App).hashes;
}
