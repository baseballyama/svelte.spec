<script module>
	export const f = () => $count;
</script>

<script>
	import { writable } from 'svelte/store';
	const count = writable(0);
</script>
