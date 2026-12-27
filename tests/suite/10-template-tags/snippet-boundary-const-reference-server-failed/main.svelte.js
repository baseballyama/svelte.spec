import { render } from 'svelte/server';
import Inner from './Inner.svelte';

export const run = () =>
	render(Inner, { props: { n: 1, o: null }, transformError: () => 'error' }).body;
