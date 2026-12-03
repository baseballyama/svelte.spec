export class C {
	static {
		let x = $derived.by(() => 1);
		console.log(x);
	}
}
