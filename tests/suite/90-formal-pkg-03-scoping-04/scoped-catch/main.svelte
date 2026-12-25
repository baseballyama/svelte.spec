<script>
	import { writable } from 'svelte/store';
	const a = writable(1);
</script>

{#await 1}{:catch a}{$a}{/await}
