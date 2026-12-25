<script>
	import { writable } from 'svelte/store';
	const a = writable(1);
	function f() {
		{
			var a;
		}
		return $a;
	}
</script>
