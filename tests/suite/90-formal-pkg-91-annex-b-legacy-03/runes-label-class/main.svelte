<script>
	let n = $state(0);
	class A {
		a = $state(1);
		constructor() {
			$: this.a = 2;
			this.b = $state(3);
			{
				$: this.b = 4;
			}
		}
		m() {
			$: n = 1;
		}
	}
	const a = new A();
</script>

{a.a}{n}
