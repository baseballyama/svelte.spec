export function f() {
	let a = 1;
	$effect.root(() => {});
	return a;
}
