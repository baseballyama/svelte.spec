export function run() {
	const operations = [
		(a) => a.push(4, 5),
		(a) => a.pop(),
		(a) => a.shift(),
		(a) => a.unshift(0),
		(a) => a.splice(1, 1, 'x', 'y'),
		(a) => a.sort(),
		(a) => a.reverse(),
		(a) => a.fill(7, 1, 2),
		(a) => a.copyWithin(0, 2)
	];
	const plain = [3, 1, 2];
	const proxy = $state([3, 1, 2]);
	const results = [];
	for (const operation of operations) {
		const r1 = operation(plain);
		const r2 = operation(proxy);
		results.push(JSON.stringify(plain) === JSON.stringify(proxy) && JSON.stringify(r1) === JSON.stringify(r2));
	}
	return results;
}
