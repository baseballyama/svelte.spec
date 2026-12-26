const p = Promise.resolve(1);
const x = $derived(await p);
export const get = () => x;
