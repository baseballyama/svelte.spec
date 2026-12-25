let state = 1;
let derived = 2, effect = 3;
export const s = $state(state);
const d = $derived(derived);
export const g = () => d;
export const r = $effect.root(() => effect);
state = 2;
