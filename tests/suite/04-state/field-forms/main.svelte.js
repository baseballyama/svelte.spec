import { flushSync } from 'svelte';

class Fields {
	a = $state(0);
	#b = $state(0);
	'aria-pressed' = $state(false);
	0 = $state(0);
	#e;

	constructor() {
		this.c = $state(0);
		this.#e = $state.raw(0);
		this['d'] = $state(0);
	}

	get b() {
		return this.#b;
	}

	get e() {
		return this.#e;
	}

	bump() {
		this.a++;
		this.#b++;
		this['aria-pressed'] = true;
		this[0]++;
		this.c++;
		this.#e++;
		this.d++;
	}
}

export function run() {
	const log = [];
	const f = new Fields();
	const stop = $effect.root(() => {
		$effect(() => {
			log.push([f.a, f.b, f['aria-pressed'], f[0], f.c, f.e, f.d].join(' '));
		});
	});
	flushSync();
	f.bump();
	flushSync();
	stop();
	return log;
}
