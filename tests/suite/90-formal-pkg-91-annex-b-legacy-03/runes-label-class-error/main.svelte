<script>
	class A {
		constructor() {
			$: this.b = 4;
			this.b = $state(3);
		}
	}
	new A();
</script>

<p>text</p>
