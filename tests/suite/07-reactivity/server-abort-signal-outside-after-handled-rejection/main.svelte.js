import { getAbortSignal } from 'svelte';
import { render } from 'svelte/server';
import App from './App.svelte';

/** Calls getAbortSignal() outside while App, whose boundary has handled a rejection, waits for q. */
export async function run() {
	const p = Promise.withResolvers();
	const q = Promise.withResolvers();
	const rendering = render(App, {
		props: { p: p.promise, q: q.promise },
		transformError: () => 'error'
	}).then((result) => result.body);

	p.reject(new Error('rejected'));
	await new Promise((f) => setTimeout(f, 10));
	const outside = getAbortSignal();
	q.resolve(1);
	const body = await rendering;
	return { body, aborted: outside.aborted };
}
