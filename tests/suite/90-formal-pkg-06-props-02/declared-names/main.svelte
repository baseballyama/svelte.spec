<script>
	function f($props, $host, $inspect) {
		return [$props(1), $props(...[]), $props(), $host(1), $inspect()];
	}
</script>
