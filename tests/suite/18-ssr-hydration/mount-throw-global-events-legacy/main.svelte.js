import { mount, flushSync } from 'svelte';
import Outer from './Outer.svelte';

export function run(target) {
	let error = null;
	try {
		mount(Outer, { target });
	} catch (e) {
		error = e;
	}
	flushSync();
	return error;
}
