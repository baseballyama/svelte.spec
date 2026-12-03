// one function per attachment and value, created once, which logs its calls and cleanups
const made = new Map();
export const fn = (i, v) => {
	const key = i + ':' + v;
	if (!made.has(key))
		made.set(key, (node) => {
			console.log('call ' + i + ' ' + v + ' ' + node.tagName);
			return () => console.log('cleanup ' + i + ' ' + v);
		});
	return made.get(key);
};
