<script>
	class A {
		constructor() {
			this.a = this;
		}
	}
	const state = $state(new A());

	const plain = $state({ child: {} });
	plain.child.parent = plain;

	$inspect(state, plain).with((type, s, p) => {
		console.log(type, s.a === s, s !== state, p.child.parent === p, p !== plain);
	});
</script>
