import { mount } from 'svelte';
import App from './App.svelte';

export function run(target) {
	target.innerHTML = '<b>first</b><i>last</i>';
	const anchor = target.querySelector('i');
	let error = null;
	try {
		mount(App, { target, anchor });
	} catch (e) {
		error = e;
	}
	return error;
}
