export function run() {
	const results = [];
	for (const value of [-1, NaN]) {
		const a = $state([1, 2, 3]);
		let threw = false;
		try {
			a.length = value;
		} catch (e) {
			threw = e instanceof RangeError;
		}
		results.push([threw, a.length, JSON.stringify(a)]);
	}
	return results;
}
