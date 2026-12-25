const p = Promise.resolve(1);
const x = $derived(async () => await p);
export const get = () => x;
