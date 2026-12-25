let { a, b: [c = 1, ...r] } = $state.snapshot({ n: 1 });
