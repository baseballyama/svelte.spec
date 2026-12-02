export function run() {
	const s = $state([1]);
	Object.setPrototypeOf(s, null);
}
