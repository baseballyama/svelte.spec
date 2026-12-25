const a = new (class {})();
const b = () => new (class {})();
export function f() {
	return [new (class {})(), a, b];
}
