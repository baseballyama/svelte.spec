<script>
	import { writable } from 'svelte/store';
	const s = writable(0);
	function f(s) {
		return s;
	}
	function g() {
		return $s;
	}
</script>

<p>{f(1)}{g()}</p>
