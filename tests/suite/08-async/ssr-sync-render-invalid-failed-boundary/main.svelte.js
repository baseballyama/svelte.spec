import { render } from 'svelte/server';
import Async from './Async.svelte';

export function with_transform() {
	const seen = [];
	const { body } = render(Async, { transformError: (e) => (seen.push(e), 'T') });
	return { body, seen };
}

export function without_transform() {
	return render(Async).body;
}
