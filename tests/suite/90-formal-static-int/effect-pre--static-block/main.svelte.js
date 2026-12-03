export class C {
	static {
		let x = $effect.pre(() => {});
		console.log(x);
	}
}
