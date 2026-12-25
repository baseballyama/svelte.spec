export let open = 'open';
export let closed = 'closed';
export let mix = (C) => { globalThis.__p1901_calls.push(C); console.log('mix'); const K0 = class extends C { lib = 1; libm() { return 'member 30'; } }; return K0; };
