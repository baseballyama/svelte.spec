import { flushSync } from 'svelte';

export function run() {
	const log = [];
	let n = $state(NaN);
	let z = $state(0);
	let s = $state('a');
	const o = $state({ p: 1, nested: { q: 1 } });
	const nested = o.nested;

	const stop = $effect.root(() => {
		$effect(() => {
			log.push(`n ${n}`);
		});
		$effect(() => {
			log.push(`z ${Object.is(z, -0) ? '-0' : z}`);
		});
		$effect(() => {
			log.push(`s ${s}`);
		});
		$effect(() => {
			log.push(`p ${o.p}`);
		});
		$effect(() => {
			log.push(`nested ${o.nested.q}`);
		});
	});
	flushSync();
	log.length = 0;

	n = NaN;
	z = -0;
	s = 'a';
	o.p = 1;
	o.nested = nested;
	flushSync();
	stop();
	return log;
}
