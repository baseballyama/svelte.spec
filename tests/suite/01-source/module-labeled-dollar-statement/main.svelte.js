let a = 1;
let b = 0;
$: b = a * 2;
a = 5;
export function get() {
	return b;
}
