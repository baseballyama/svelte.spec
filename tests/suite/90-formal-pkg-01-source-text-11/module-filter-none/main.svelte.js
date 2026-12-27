let s = $state(0);
export const first = s;
export function f() {
	class Inner {}
	return new Inner();
}
export const g = () => new (class {})();
