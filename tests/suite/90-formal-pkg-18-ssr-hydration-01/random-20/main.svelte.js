import { render } from 'svelte/server';
import App from './App.svelte';

export const run = (options) => (options === undefined ? render(App) : render(App, options));
