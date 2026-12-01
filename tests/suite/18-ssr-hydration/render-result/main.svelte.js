import { render } from 'svelte/server';
import App from './App.svelte';

export function run() {
	const result = render(App, { props: { name: 'world' } });
	return {
		head: result.head,
		body: result.body,
		head2: result.head,
		body2: result.body,
		html: result.html,
		then: typeof result.then
	};
}
