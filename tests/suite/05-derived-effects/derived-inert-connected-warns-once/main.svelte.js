import { flushSync } from 'svelte';

let n = $state(1);

export function run() {
	const log = [];
	let read;
	const cleanup = $effect.root(() => {
		const d = $derived.by(() => {
			log.push(`evaluate ${n}`);
			return n;
		});
		read = () => d;
		read();
	});
	const cleanup2 = $effect.root(() => {
		$effect(() => {
			read();
		});
	});
	flushSync();
	cleanup();
	n = 2;
	log.push(read(), read(), read());
	flushSync();
	cleanup2();
	return log;
}
