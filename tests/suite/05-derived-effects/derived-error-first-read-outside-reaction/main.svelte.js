import { flushSync } from 'svelte';

let x = $state(1);
const d = $derived.by(() => {
	if (x > 0) throw `error ${x}`;
	return x;
});

function read() {
	try {
		return d;
	} catch (e) {
		return e;
	}
}

export function run() {
	const log = [];
	log.push(read());
	const cleanup = $effect.root(() => {
		$effect(() => {
			log.push(['effect', read()]);
		});
	});
	flushSync();
	x = 0;
	log.push(read());
	flushSync();
	cleanup();
	return log;
}
