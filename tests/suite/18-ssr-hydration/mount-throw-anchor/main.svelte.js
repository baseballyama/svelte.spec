import { mount } from 'svelte';
import App from './App.svelte';

export function prepare(target) {
	target.innerHTML = '<b>first</b><i>last</i>';
	return target.querySelector('i');
}

export function run(target, anchor) {
	let error = null;
	try {
		mount(App, { target, anchor });
	} catch (e) {
		error = e;
	}
	return error;
}
