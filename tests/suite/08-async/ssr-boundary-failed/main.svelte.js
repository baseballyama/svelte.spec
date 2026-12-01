import { render } from 'svelte/server';
import Failing from './Failing.svelte';

export async function with_transform() {
	return (await render(Failing, { transformError: (e) => ({ message: 'T:' + e.message }) })).body;
}

export async function without_transform() {
	try {
		await render(Failing);
		return 'resolved';
	} catch (e) {
		return 'rejected ' + e.message;
	}
}
