export function f(a = $effect.root(() => {})) {
	return a;
}
