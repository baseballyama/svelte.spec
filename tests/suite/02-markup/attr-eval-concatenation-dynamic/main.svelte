<script>
	let { values = [null, undefined, 0, false, 1.5, { toString: () => 'S' }, ['a', 'b']] } = $props();
</script>

<div a="x{values[0]}y{values[1]}z" b="[{values[2]}|{values[3]}|{values[4]}]" c="<{values[5]}>" d="({values[6]})"></div>
