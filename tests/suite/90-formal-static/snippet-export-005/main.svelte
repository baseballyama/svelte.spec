<script module>
	import { writable } from 'svelte/store';
	export const m = 1;
	export const store = writable(0);
	export { s };
</script>

<script>
	let i = $state(0);
</script>

{#snippet other()}o{/snippet}
{#snippet bad()}{i}{/snippet}
{#snippet s(p)}{@render other()}{/snippet}
