export class C {
	static {
		let x = $effect.root(() => {});
		console.log(x);
	}
}
