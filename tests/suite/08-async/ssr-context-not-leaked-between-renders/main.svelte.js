import { render } from 'svelte/server';
import Reader from './Reader.svelte';
import Other from './Other.svelte';

/**
 * Renders Reader, whose async function reads a context after an await, and resumes that function
 * while Other, rendered with another context, is suspended after one of its own awaits.
 */
export async function run() {
	const gate = Promise.withResolvers();
	const first = Promise.withResolvers();
	const entered = Promise.withResolvers();
	const second = Promise.withResolvers();

	const reader = render(Reader, {
		props: { gate: gate.promise },
		context: new Map([['secret', 'reader']])
	}).then(
		(result) => result.body,
		() => 'error'
	);
	const other = render(Other, {
		props: { first: first.promise, second: second.promise, entered: entered.resolve },
		context: new Map([['secret', 'other']])
	}).then((result) => result.body);

	first.resolve();
	await entered.promise;
	gate.resolve();

	const result = await reader;
	second.resolve();
	await other;
	return result;
}
