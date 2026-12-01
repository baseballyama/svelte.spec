import { render } from 'svelte/server';
import App from './App.svelte';

export function sync() {
	try {
		render(App, { props: { fail: true } }).body;
	} catch (e) {
		return e;
	}
	return null;
}

export async function awaited() {
	try {
		await render(App, { props: { fail: true } });
	} catch (e) {
		return e;
	}
	return null;
}
