<script>
	import { writable } from 'svelte/store';
	const a = writable(1);
</script>

{#if true}{let a = 1}{$a}{/if}
