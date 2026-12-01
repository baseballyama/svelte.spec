export function run() {
	const a = $state([1, 2, 3]);
	a.length = '0';
	let threw = null;
	const b = $state([1, 2, 3]);
	try {
		b.length = 1.5;
	} catch (e) {
		threw = e instanceof RangeError;
	}
	return [a.length, 1 in a, JSON.stringify(a), threw, b.length, b[2]];
}
