import { mount } from 'svelte';
import Boom from './Boom.svelte';

export function run(target) {
	target.innerHTML = '<b>existing</b>';
	let error = null;
	try {
		mount(Boom, { target });
	} catch (e) {
		error = e;
	}
	return error;
}
