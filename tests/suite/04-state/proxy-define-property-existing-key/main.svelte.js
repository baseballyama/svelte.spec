import { flushSync } from 'svelte';

export function run() {
	const log = [];
	const raw = { n: 2 };
	const s = $state({ a: { n: 1 } });
	const stop = $effect.root(() => {
		$effect(() => {
			log.push(s.a.n);
		});
	});
	flushSync();
	Object.defineProperty(s, 'a', { value: raw, writable: true, enumerable: true, configurable: true });
	flushSync();
	const proxied = s.a !== raw;
	s.a.n = 3;
	flushSync();
	stop();
	return [log, proxied, raw.n];
}
