class Point {
	constructor(x) {
		this.x = x;
	}

	toJSON() {
		return { kind: 'point', x: this.x };
	}
}

export function run() {
	const data = $state({ point: new Point(1) });
	return $state.snapshot(data);
}
