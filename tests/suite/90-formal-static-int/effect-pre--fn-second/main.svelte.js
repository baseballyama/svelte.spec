export function f() {
	let a = 1;
	$effect.pre(() => {});
	return a;
}
