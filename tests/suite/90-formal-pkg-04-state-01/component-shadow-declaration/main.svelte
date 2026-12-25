<script>
	function f($state, $derived, $props) { let x = $state(1, 2); const y = $derived(); let { z } = $props(1); return [x, y, z]; }
</script>
