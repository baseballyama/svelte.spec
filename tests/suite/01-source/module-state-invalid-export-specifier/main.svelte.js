let count = $state(0);
export function inc() {
	count += 1;
}
export { count as value };
