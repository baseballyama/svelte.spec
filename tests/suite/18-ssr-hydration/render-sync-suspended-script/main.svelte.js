import { render } from 'svelte/server';
import Independent from './Independent.svelte';
import Dependent from './Dependent.svelte';

export function result(name) {
	return render(name === 'Dependent' ? Dependent : Independent, { props: { p: 'P' } });
}

export function body(name) {
	return result(name).body;
}
