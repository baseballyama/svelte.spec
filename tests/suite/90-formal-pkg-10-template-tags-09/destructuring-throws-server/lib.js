export const J = JSON.stringify;

/** An attachment that logs its runs and teardowns. */
export const probe = (v) => () => {
	console.log('+' + v);
	return () => console.log('-' + v);
};

export const none = null;
export const set = new Set([1, 2, 3]);
