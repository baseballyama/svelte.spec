export function run() {
	const s = $state({});
	s.toString = () => 'custom';
	s.constructor = 5;
	const list = $state([1]);
	const map = () => 'mapped';
	list.map = map;
	return [String(s), s.constructor, Object.keys(s).join(','), list.map === map];
}
