export function run() {
	const s = $state({ b: 1, a: 2 });
	s.c = 3;
	delete s.b;
	const afterDelete = Object.keys(s).join(',');
	s.b = 4;
	const list = $state([1, 2]);
	list.push(3);
	const forIn = [];
	for (const key in s) forIn.push(key);
	return [afterDelete, Object.keys(s).join(','), forIn.join(','), Object.keys(list).join(','), JSON.stringify({ ...s })];
}
