import { render } from 'svelte/server';
import Async from './Async.svelte';

export function sync_body() {
	return render(Async).body;
}
