const p = Promise.resolve(1);
export class A {
	async m() {
		const x = $derived([await p]);
		return () => x;
	}
}
