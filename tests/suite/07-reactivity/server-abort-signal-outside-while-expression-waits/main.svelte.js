import { getAbortSignal } from 'svelte';
import { render } from 'svelte/server';
import App from './App.svelte';

/** Calls getAbortSignal() outside while the second await of an expression of App waits. */
export async function run() {
	const b = Promise.withResolvers();
	let inside;
	const rendering = render(App, {
		props: { a: Promise.resolve(1), b: b.promise, seen: (signal) => (inside = signal) }
	}).then((result) => result.body);

	await new Promise((f) => setTimeout(f, 10));
	const outside = getAbortSignal();
	b.resolve(2);
	const body = await rendering;
	return { body, same: outside === inside, aborted: outside.aborted };
}
