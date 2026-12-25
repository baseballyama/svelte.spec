<script>
	import { writable } from 'svelte/store';
	const a = writable(1);
	try {
	} catch (a) {
		console.log($a);
	}
</script>
