let count = $state(0);
const double = $derived(count * 2);
export function get_double() {
	return double;
}
