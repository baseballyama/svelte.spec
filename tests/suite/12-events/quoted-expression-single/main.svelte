<script>
	let count = $state(0);
	function handler() {
		count++;
	}
</script>

<button onclick='{handler}'>add</button>
<output>{count}</output>
