export function run() {
	const p = $state({ a: 1 });
	const q = $state(p);
	let r = $state(null);
	r = p;
	const holder = $state({ child: null });
	holder.child = p;
	return [q === p, r === p, holder.child === p];
}
