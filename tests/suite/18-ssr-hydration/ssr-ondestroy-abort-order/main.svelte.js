import { render } from 'svelte/server';
import App from './App.svelte';

export async function run() {
	console.log('sync');
	render(App).body;
	console.log('await');
	await render(App);
	return 'done';
}

