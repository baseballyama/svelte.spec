class Point {
	x = 1;
}

export function run() {
	const values = [
		new Point(),
		Object.create(null),
		Object.create({ inherited: true }),
		new Date(0),
		new Map(),
		new Set(),
		() => {},
		document.createElement('div'),
		1,
		'text',
		null,
		undefined
	];
	return values.map((value) => {
		const s = $state(value);
		return s === value;
	});
}
