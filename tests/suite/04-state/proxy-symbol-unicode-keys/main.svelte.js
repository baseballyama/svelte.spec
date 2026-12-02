import { flushSync } from 'svelte';

export function run() {
	const sym = Symbol('k');
	const key = 'ключ 🎉';
	const o = $state({});
	const log = [];
	const stop = $effect.root(() => {
		$effect(() => {
			log.push(`get ${String(o[sym])} ${String(o[key])}`);
		});
		$effect(() => {
			log.push(`keys ${Reflect.ownKeys(o).length} ${Object.keys(o).join()}`);
		});
	});
	flushSync();
	o[sym] = 1;
	flushSync();
	o[key] = 2;
	flushSync();
	delete o[sym];
	flushSync();
	stop();
	return log;
}
