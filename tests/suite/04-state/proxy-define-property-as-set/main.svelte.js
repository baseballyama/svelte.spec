import { flushSync } from 'svelte';

export function run() {
	const log = [];
	const raw = { n: 1 };
	const s = $state({ a: 1 });
	const stop = $effect.root(() => {
		$effect(() => {
			log.push(Object.keys(s).join(','));
		});
	});
	flushSync();
	Object.defineProperty(s, 'b', { value: raw, writable: true, enumerable: true, configurable: true });
	flushSync();
	stop();
	return [log, s.b !== raw];
}
