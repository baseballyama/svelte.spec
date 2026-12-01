<script module>
	import { writable } from 'svelte/store';
	const s = writable(1);
	export { foo };
</script>

{#snippet foo()}{$s}{/snippet}
