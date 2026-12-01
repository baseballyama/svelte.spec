export function run() {
	const object = { a: 1 };
	const array = [1];
	const parsed = JSON.parse('{"a":{"b":1}}');
	const frozen = Object.freeze({ a: 1 });
	const s1 = $state(object);
	const s2 = $state(array);
	const s3 = $state(parsed);
	const s4 = $state(frozen);
	return [s1 !== object, s2 !== array, s3 !== parsed, s3.a !== parsed.a, s4 !== frozen, s4.a];
}
