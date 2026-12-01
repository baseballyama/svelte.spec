export function run() {
	const s = $state({});
	Object.setPrototypeOf(s, Object.prototype);
}
