<script>
	let n = $state(1);
	let a = $derived(n);
	const b = $derived.by(() => n * 2);
	let { c } = $derived({ c: n });
	function f() {
		let d = $derived(n + 1);
		return () => d;
	}
	class A {
		e = $derived(n);
		#f = $derived.by(() => n);
		constructor() {
			this.g = $derived(n);
			this.#h = $derived(n);
		}
		#h;
	}
	const use = () => console.log(a, b, c, f, A);
	console.log(use);
</script>
