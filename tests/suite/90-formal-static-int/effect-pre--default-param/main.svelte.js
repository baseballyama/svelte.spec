export function f(a = $effect.pre(() => {})) {
	return a;
}
