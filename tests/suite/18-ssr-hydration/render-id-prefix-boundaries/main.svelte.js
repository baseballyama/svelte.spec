import { render } from 'svelte/server';
import App from './App.svelte';

const ids = (html) => [...html.matchAll(/ id="([^"]*)"/g)].map((m) => m[1]);

export async function run() {
	return {
		none: ids(render(App).body),
		empty: ids(render(App, { idPrefix: '' }).body),
		unicode: ids(render(App, { idPrefix: 'ü日-' }).body),
		awaited: ids((await render(App, { idPrefix: 'aw' })).body)
	};
}
