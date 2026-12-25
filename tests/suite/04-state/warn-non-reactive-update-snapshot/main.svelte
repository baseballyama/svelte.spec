<script>
	let a = $state.snapshot({});
	let b = $effect.tracking();
	function update() {
		a = {};
		b = true;
	}
</script>

<button onclick={update}>{a}{b}</button>
