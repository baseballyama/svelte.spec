export function run() {
	const a = $state([1, 2, 3]);
	let threw = false;
	try {
		a.length = -1;
	} catch (e) {
		threw = e instanceof RangeError;
	}
	return [threw, a.length, JSON.stringify(a)];
}
