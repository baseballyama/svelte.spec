<script>
	let v = $state({
		valueOf() {
			return 1;
		},
		toString() {
			return 'str';
		}
	});
</script>

<div contenteditable bind:textContent={v}></div>
