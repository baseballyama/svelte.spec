<script>
	class Predeclared {
		a = 1;
		count;
		b;
		constructor() {
			this.c = 1;
			this.count = $state(0);
			this.count = 1;
		}
	}

	class Literal {
		constructor() {
			this.count = $state(1);
			this.a = 1;
		}
		'count';
	}

	class Plain {
		a;
		constructor() {
			this.count = $state(1);
			this.b = 1;
		}
	}

	class Body {
		static s = 1;
		count = $state(1);
		#d = 1;
		get d() {
			return this.#d;
		}
		a = 1;
	}

	const objects = [new Predeclared(), new Literal(), new Plain(), new Body()];
</script>

{#each objects as o}
	<button onclick={() => o.count++}>{Object.keys(o).join(' ')}: {o.count}</button>
{/each}
