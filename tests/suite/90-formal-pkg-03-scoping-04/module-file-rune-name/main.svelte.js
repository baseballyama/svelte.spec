import { state } from './state.js';

export const derived = (x) => x + state;

let value = $state(derived(1));
let twice = $derived(value * 2);

export const read = () => twice;
