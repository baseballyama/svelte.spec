import { render } from 'svelte/server';
import Independent from './Independent.svelte';

export function sync_body() {
	return render(Independent).body;
}
