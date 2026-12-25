<script>
	function f() {
		x = 1;
		y++;
		[x, ...z] = [];
	}
</script>

<button onclick={() => { x = 1; ({ y } = {}); }}>x</button>
