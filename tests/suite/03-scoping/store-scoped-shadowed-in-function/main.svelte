<script>
	import { writable } from 'svelte/store';
	const store = writable(0);
	function f() {
		let store = 1;
		$store = 2;
	}
</script>
