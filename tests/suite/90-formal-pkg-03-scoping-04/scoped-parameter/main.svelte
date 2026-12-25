<script>
	import { writable } from 'svelte/store';
	const a = writable(1);
	function f(a) {
		return $a;
	}
</script>
