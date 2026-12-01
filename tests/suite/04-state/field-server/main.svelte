<script>
	class Box {
		value = $state(1);
		#secret = $state.raw('s');

		constructor() {
			this.label = $state('box');
		}

		get secret() {
			return this.#secret;
		}
	}

	const box = new Box();
	box.value = 2;
	box.label += '!';
</script>

<p>{box.label} {box.value} {box.secret}</p>
