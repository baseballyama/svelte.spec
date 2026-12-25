<script>
	let value = $state('initial');
	let checked = $state(true);
	let count = $state(0);

	function change() {
		value = 'changed';
		checked = false;
	}
</script>

<input {value} title={count} />
<input type="checkbox" {checked} title={count} />
<button onclick={() => (count += 1)}>count</button>
<button onclick={change}>change</button>
