<script>
	import { writable } from 'svelte/store';
	const count = writable(0);
	export function get_count() {
		return $count;
	}
	export function increment() {
		$count++;
	}
</script>

<p>x</p>
