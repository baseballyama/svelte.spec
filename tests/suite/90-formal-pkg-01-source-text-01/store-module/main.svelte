<script module>
	import { writable } from 'svelte/store';
	export const state = writable(0);
</script>

<script>
	let x = 0, y;
	$: y = x;
</script>

{$state}
