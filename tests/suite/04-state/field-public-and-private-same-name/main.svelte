<script>
	class Box {
		count = $state(0);
		#count = $state(10);

		get hidden() {
			return this.#count;
		}

		bumpHidden() {
			this.#count++;
		}
	}

	const box = new Box();
</script>

<button onclick={() => box.count++}>public</button>
<button onclick={() => box.bumpHidden()}>private</button>
<p>{box.count} {box.hidden}</p>
