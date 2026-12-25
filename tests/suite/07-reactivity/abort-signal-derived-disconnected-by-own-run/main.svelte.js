import { getAbortSignal } from 'svelte';

let a = $state(0);
let read;

export const set = (v) => (a = v);
export const get = () => read();

export const start = () =>
	$effect.root(() => {
		const stop = $effect.root(() => {
			$effect(() => {
				value;
			});
		});

		const value = $derived.by(() => {
			console.log('evaluate ' + a);
			getAbortSignal().onabort = () => console.log('abort');
			if (a > 0) stop();
			return a;
		});

		read = () => value;
	});
