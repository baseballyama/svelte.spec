export const s = $state({ a: 1 });
const d = $derived(s.a);
export const get = () => d;
