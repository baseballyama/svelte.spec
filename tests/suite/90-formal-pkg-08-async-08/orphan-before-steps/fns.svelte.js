export async function f0(api) {
	api.say(1);
	const x0 = $derived(await api.load(0));
	api.say(2);
}

export async function f1(api) {
	const x0 = $derived(await api.load(2));
	api.say(3);
}

export async function f2(api) {
	const x1 = await api.load(3);
	api.say(4);
	const x2 = $derived(await api.load(4));
	api.say(5);
}

export async function f3(api) {
	const x0 = $derived(await api.load(5));
	api.say(11);
}
