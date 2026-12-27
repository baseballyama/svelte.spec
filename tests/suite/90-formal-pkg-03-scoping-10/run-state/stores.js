import { readable } from 'svelte/store';

const store = readable((x) => `store ${x}`);
export { store as state, store as derived, store as effect };
