<script>
	class Body0 {
		x = $state(0);
		'aria-pressed' = $state(1);
		0 = $state(2);
	}

	class Ctor0 {
		constructor() {
			const base = 0;
			this.x = $state(base + 0);
			this['aria-pressed'] = $state(base + 1);
			this[0] = $state(base + 2);
		}
	}

	class Body1 {
		x = $state.raw(0);
		'aria-pressed' = $state.raw(1);
		0 = $state.raw(2);
	}

	class Ctor1 {
		constructor() {
			const base = 0;
			this.x = $state.raw(base + 0);
			this['aria-pressed'] = $state.raw(base + 1);
			this[0] = $state.raw(base + 2);
		}
	}

	const objects = [new Body0(), new Ctor0(), new Body1(), new Ctor1()];
</script>

{#each objects as o}
	<button onclick={() => (o.x += 10)}>{o.x}</button>
	<button onclick={() => (o['aria-pressed'] += 10)}>{o['aria-pressed']}</button>
	<button onclick={() => (o[0] += 10)}>{o[0]}</button>
{/each}
