<script module>
	export function f() {
		return $s;
	}
</script>

<script>
	import { writable } from 'svelte/store';
	const s = writable(0);
</script>
