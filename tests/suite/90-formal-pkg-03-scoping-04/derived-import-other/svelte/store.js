import { call } from '../stores.js';

export { readable } from 'svelte/store';
export const derived = call('derived');
