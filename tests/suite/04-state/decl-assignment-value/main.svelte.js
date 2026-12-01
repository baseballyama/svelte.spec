export function run() {
	const object = { a: 1 };

	let x = $state(null);
	const result = (x = object);

	let y = $state(null);
	const nullish = (y ??= object);

	let z = $state.raw(null);
	const raw = (z = object);

	return {
		resultIsStored: result === x,
		storedIsProxy: x !== object,
		nullishIsStored: nullish === y,
		nullishIsProxy: y !== object,
		rawIsObject: raw === object && z === object
	};
}
