import { render } from 'svelte/server';
import Runes from './Runes.svelte';
import Legacy from './Legacy.svelte';

function attempt(component) {
	try {
		// read body inside the try: the render may happen when body is read
		return 'rendered: ' + render(component).body;
	} catch (error) {
		return error instanceof ReferenceError ? 'ReferenceError' : String(error);
	}
}

export function run() {
	return { runes: attempt(Runes), legacy: attempt(Legacy) };
}
