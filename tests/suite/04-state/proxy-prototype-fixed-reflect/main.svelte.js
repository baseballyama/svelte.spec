export function run() {
	const s = $state([]);
	Reflect.setPrototypeOf(s, null);
}
