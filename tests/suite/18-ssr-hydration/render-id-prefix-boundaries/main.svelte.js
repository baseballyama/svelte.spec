import { render } from 'svelte/server';
import App from './App.svelte';

export async function run() {
	return {
		none: render(App).body,
		empty: render(App, { idPrefix: '' }).body,
		unicode: render(App, { idPrefix: 'ü日-' }).body,
		awaited: (await render(App, { idPrefix: 'aw' })).body
	};
}
