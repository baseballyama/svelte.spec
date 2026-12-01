export function run() {
	const object = { a: 1, b: 2, list: [1] };
	const s = $state(object);
	s.a = 10;
	s.c = 3;
	delete s.b;
	s.list.push(2);
	s.list.length = 0;
	return [JSON.stringify(object), JSON.stringify(s)];
}
