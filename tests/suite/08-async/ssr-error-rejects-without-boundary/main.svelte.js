import { render } from 'svelte/server';
import Failing from './Failing.svelte';

export async function with_transform() {
	try {
		await render(Failing, { transformError: (e) => ({ message: e.message }) });
		return 'resolved';
	} catch (e) {
		return 'rejected ' + e.message;
	}
}
