let count = $state(0);
class A {}
export function up() {
	count += 1;
	return [count, new A()];
}
