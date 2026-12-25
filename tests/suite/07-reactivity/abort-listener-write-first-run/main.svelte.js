import { getAbortSignal } from 'svelte';

let a = $state(0);
let b = $state(0);
let read;

export const get = () => read();
export const set = (v) => (a = v);

export const start = () =>
	$effect.root(() => {
		const value = $derived.by(() => {
			getAbortSignal().onabort = () => (b = 5);
			return a;
		});

		read = () => value;
	});

export const watch = () =>
	$effect.root(() => {
		$effect(() => {
			console.log('effect ' + b);
			value();
		});
		const value = () => read();
	});
