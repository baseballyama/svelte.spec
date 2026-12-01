<script>
	class Counter {
		count = $state(0);

		increment = () => {
			this.count++;
		};
	}

	class Labelled extends Counter {
		constructor(label) {
			super();
			const upper = label.toUpperCase();
			this.label = $state(upper);
		}
	}

	const counter = new Labelled('clicks');
</script>

<button onclick={counter.increment}>{counter.label}: {counter.count}</button>
<button onclick={() => (counter.label = 'taps')}>rename</button>
