export function run() {
	const f = Object.setPrototypeOf(() => 1, Object.prototype);
	const s = $state(f);
	const holder = $state({ f });
	return [s === f, holder.f === f];
}
