import { render } from 'svelte/server';
import App from './App.svelte';

export async function run() {
	let release;
	const b = new Promise((r) => (release = r));
	const result = render(App, { props: { a: Promise.reject('x'), b }, transformError: (e) => e }).then((r) => r.body);
	setTimeout(() => release('b'), 5);
	return await result;
}
