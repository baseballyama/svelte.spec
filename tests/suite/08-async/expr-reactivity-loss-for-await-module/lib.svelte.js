export const values = $state([1, 2]);

export async function total() {
	let sum = 0;
	for await (const n of values) {
		sum += n;
	}
	return sum;
}
