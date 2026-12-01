<script>
	import { writable } from 'svelte/store';
	function f() {
		const s = writable(0);
		return $s;
	}
</script>
