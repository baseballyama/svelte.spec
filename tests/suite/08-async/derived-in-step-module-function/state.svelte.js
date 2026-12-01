export async function create(promise) {
	let value = $derived(await promise);

	return {
		get value() {
			return value;
		}
	};
}
