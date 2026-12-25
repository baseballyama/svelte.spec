let n = $state(1);
const d = $derived.by(() => n + d);

export const get = () => d;
export const set = (v) => (n = v);
