<script>
	function write(value) {
		return (foo = value);
	}

	let foo = $derived('x');
	let bar = write('y');

	const ctx = {
		get later() {
			return later;
		}
	};

	let later = $derived.by(() => 'LATER');
</script>

<p>{foo}:{bar}</p>
<p>{ctx.later}</p>
<input bind:value={later} />
