<script>
	import { writable } from 'svelte/store';
	export let a = writable(1);
	export let b = writable(1);
</script>

{$a}
