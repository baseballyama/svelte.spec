import { render } from 'svelte/server';
import App from './App.svelte';

export function run() {
	return {
		given: render(App, { props: { name: 'x', count: 2, extra: 'e' } }).body,
		none: render(App).body,
		undef: render(App, { props: { name: undefined } }).body
	};
}
