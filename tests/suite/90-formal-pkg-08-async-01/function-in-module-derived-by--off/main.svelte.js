const p = Promise.resolve(1);
const x = $derived.by(async () => await p);
export const get = () => x;
