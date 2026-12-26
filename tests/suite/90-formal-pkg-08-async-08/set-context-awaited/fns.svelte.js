import { getContext, setContext } from 'svelte';

export async function f0(api) {
	api.say(1);
	setContext(0, 2);
	api.say(2);
}
