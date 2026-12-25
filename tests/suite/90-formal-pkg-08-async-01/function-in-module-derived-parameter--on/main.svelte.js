export async function f($derived, p) {
	return $derived(await p);
}
