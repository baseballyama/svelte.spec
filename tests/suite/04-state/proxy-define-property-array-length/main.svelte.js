import { flushSync } from 'svelte';

export function run() {
	const log = [];
	const a = $state([1, 2, 3]);
	const stop = $effect.root(() => {
		$effect(() => {
			log.push(a.length);
		});
	});
	flushSync();
	Object.defineProperty(a, 'length', { value: 1 });
	flushSync();
	stop();
	return [log, JSON.stringify(a), a.length];
}
