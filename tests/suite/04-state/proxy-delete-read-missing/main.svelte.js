import { flushSync } from 'svelte';

export function run() {
	const o = $state({ a: 1 });
	const log = [];
	const stop = $effect.root(() => {
		$effect(() => {
			o.zz;
			log.push(Object.keys(o).join());
		});
	});
	flushSync();
	const result = delete o.zz;
	flushSync();
	stop();
	return [result, log, 'zz' in o];
}
