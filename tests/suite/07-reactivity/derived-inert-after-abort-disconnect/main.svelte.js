import { getAbortSignal } from 'svelte';

let a = $state(0);
let read;

export const set = (v) => (a = v);
export const get = () => read();

export const start = () =>
	$effect.root(() => {
		const value = $derived.by(() => {
			getAbortSignal().onabort = () => console.log('abort');
			console.log('evaluate');
			return a;
		});

		read = () => value;
	});

export const watch = () =>
	$effect.root(() => {
		$effect(() => {
			read();
		});
	});
