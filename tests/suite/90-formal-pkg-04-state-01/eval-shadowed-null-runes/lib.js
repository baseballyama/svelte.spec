/** A function that returns its name, the `id` of its `this` value, if any, and its arguments. */
export function tag(name) {
	return function (...args) {
		return name + (this === undefined ? '' : '@' + this.id) + '(' + args.map(String).join(',') + ')';
	};
}

/** The value that `f` returns when it is called with `x`, or the kind of the exception it throws. */
export function show(f, x) {
	try {
		const v = f(x);
		return v === undefined ? 'undefined' : JSON.stringify(v);
	} catch (e) {
		return e instanceof TypeError ? 'TypeError' : 'another exception';
	}
}
