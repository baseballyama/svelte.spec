const value = await Promise.resolve(21);
export const answer = $state({ value: value * 2 });
