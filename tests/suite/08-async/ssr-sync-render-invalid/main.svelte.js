import { render } from 'svelte/server';
import Async from './Async.svelte';
import Pending from './Pending.svelte';

export function sync_body(which) {
	return render(which === 'async' ? Async : Pending).body;
}

export async function async_body() {
	return (await render(Async)).body;
}
