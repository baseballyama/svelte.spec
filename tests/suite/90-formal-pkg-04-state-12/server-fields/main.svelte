<script>
	class C0 {
		value = $state(1);
		#secret = $state.raw('s');
		list = $state([]);
		double = (this.value + this.value);
		#own;
		constructor(label) {
			this.label = $state(label);
			this.#own = $state.raw({ n: this.value });
		}
		bump(by) {
			this.#secret = (this.#secret + by);
			return (this.value = (this.value + by));
		}
		secret(_) {
			return (this.#secret + this.#own.n);
		}
	}
	let a = new C0('A');
	let b = new C0('B');
	a.value = 5;
	a.bump(2);
	b.label = (b.label + a.label);
	b.list.push('x');
</script>

<p>{a.value} {a.secret()} {a.label} {a.double} {a.list.length}</p>
<p>{b.value} {b.secret()} {b.label} {b.list[0]}</p>
<p>{b.bump(1)} {b.value} {b.secret()}</p>
