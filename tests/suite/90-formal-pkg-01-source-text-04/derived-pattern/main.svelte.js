export let { a, b: [c = 1, ...r] } = $derived.by(() => ({ a: 1, b: [2] }));
