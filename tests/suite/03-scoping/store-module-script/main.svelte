<script module>
	import { writable } from 'svelte/store';
	const s = writable(0);
	console.log($s);
</script>
