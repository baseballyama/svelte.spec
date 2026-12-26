import { getAbortSignal, flushSync } from 'svelte';

let n = $state(1);

export function all() {
	let read;
	let signal;
	const destroyOwner = $effect.root(() => {
		const d = $derived.by(() => {
			signal = getAbortSignal();
			return n * 2;
		});
		read = () => d;
	});
	const destroyReader = $effect.root(() => {
		$effect(() => {
			read();
		});
	});
	flushSync();
	destroyOwner();
	const before = signal.aborted;
	destroyReader();
	return [before, signal.aborted, read()];
}
