<script>
	class Counter {
		count;

		constructor(count) {
			this.count = $state(count);
		}

		label;
	}

	class Labelled {
		constructor() {
			this.label = $state('a');
		}

		label;
	}

	const counter = new Counter(0);
	const labelled = new Labelled();
</script>

<button onclick={() => counter.count++}>{counter.count}</button>
<button onclick={() => (labelled.label += 'b')}>{labelled.label}</button>
