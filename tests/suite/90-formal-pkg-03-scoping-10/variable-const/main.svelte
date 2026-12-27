<script module>
	import { writable } from 'svelte/store';
	export const state = writable(1);
	let count = $state(0);
	console.log(count);
</script>

