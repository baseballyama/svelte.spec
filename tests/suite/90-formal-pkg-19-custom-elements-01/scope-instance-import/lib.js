export let MODE = 'closed';
export let mixin = (C) => { globalThis.__p1901_calls.push(C); console.log('mixin'); const K0 = class extends C { kind = 1; hello() { return 'member 11'; } static formAssociated = 'member 12'; }; return K0; };
export let other = 'other';
