export function run() {
	try {
		$state.snapshot(Object.create(Map.prototype));
		return 'no error';
	} catch (e) {
		return e instanceof TypeError ? 'TypeError' : 'other';
	}
}
