<script>
	let count = 0;
	function add() {
		count += 1;
	}
	function ping() {
		console.log('ping');
	}
</script>

<button onclick="{add}">{count}</button>
<p onping='{ping}'></p>
