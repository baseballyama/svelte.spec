export async function f0(api) {
	const x1 = await f1(api);
	api.say(1);
	return { get v() { return x1.v; } };
}

export async function f1(api) {
	const x2 = $derived(await api.load(0, api.s[0]));
	return { get v() { return x2; } };
}

export async function f2(api) {
	const x3 = $derived(await api.load(1, api.s[1]));
	api.say(x3 + 1000);
}
