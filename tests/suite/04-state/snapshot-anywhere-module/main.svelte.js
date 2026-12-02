const s = $state({ a: 1 });
export const copy = $state.snapshot(s);
export function get() {
	return [$state.snapshot(s), $state.snapshot?.(s)];
}
$state.snapshot(s);
