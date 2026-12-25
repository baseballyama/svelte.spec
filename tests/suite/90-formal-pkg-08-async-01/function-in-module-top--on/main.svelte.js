const y = await Promise.resolve(1);
const x = $derived(y);
export const get = () => x;
