import { readable } from 'svelte/store';

/** A store that holds a string. */
export const text = (name) => readable(name);
/** A store that holds a function; a rune called with the same argument returns the argument. */
export const call = (name) => readable((x) => `${name} ${x}`);
