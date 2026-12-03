export class C {
	static {
		let x = $effect(() => {});
		console.log(x);
	}
}
