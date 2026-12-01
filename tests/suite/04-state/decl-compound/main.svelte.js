export function run() {
	let n = $state(1);
	const post = n++;
	const pre = ++n;
	let s = $state('a');
	s += 'b';
	let big = $state(1n);
	big *= 3n;
	big--;
	let [a, b] = $state([1, 2]);
	[a, b] = [b, a];
	return [post, pre, n, s, String(big), typeof big, a, b];
}
