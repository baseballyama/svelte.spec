import { flushSync } from 'svelte';

let flag = $state(true);
let a = $state(1);
let b = $state(2);
let d = $derived(flag ? a : b);

export function run() {
	const log = [];
	const cleanup = $effect.root(() => {
		$effect(() => {
			log.push(d);
		});
	});
	flushSync();
	d = 98;
	flushSync();
	flag = false;
	d = 99;
	flushSync();
	b = 5;
	flushSync();
	cleanup();
	return log;
}
