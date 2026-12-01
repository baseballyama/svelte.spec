export function run() {
	let a = $state(null);
	let b = $state(null);
	const raw = { x: 1 };
	const r2 = [1];
	({ a } = { a: raw });
	[b] = [r2];
	a.x = 2;
	b.push(2);
	return [a === raw, b === r2, raw.x, a.x, r2.length, b.length];
}
