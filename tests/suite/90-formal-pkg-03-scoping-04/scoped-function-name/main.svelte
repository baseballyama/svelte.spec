<script>
	import { writable } from 'svelte/store';
	const a = writable(1);
	const f = function a() {
		return $a;
	};
</script>
