export function run() {
	const s = $state({ a: 1 });
	s.a = 2;
	s.added = 3;
	return [Object.getOwnPropertyDescriptor(s, 'a'), Object.getOwnPropertyDescriptor(s, 'added'), Object.hasOwn(s, 'added'), Object.hasOwn(s, 'nope')];
}
