<script module>
	import { writable } from 'svelte/store';
	const count = writable(0);
	export function f() {
		return $count;
	}
</script>
