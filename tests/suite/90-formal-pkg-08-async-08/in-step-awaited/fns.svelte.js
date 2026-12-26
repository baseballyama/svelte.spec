import { getContext, setContext } from 'svelte';

export async function f0(api) {
	api.say(1);
	const x5 = api.ctx(0, getContext(0));
	const x1 = $derived(await api.load(0, api.s[0]));
	api.say(x1);
	return { get v() { return x1; } };
}
