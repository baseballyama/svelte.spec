import { render } from 'svelte/server';
import Await from './Await.svelte';

export function run() {
	try {
		// read body inside the try: the render may happen when body is read
		return 'rendered: ' + render(Await).body;
	} catch (error) {
		return error instanceof ReferenceError ? 'ReferenceError' : String(error);
	}
}
