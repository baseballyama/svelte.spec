<svelte:options runes={true} />

<script>
	import { writable } from 'svelte/store';
	let v = 0;
	let w = writable(0);
	export function set() {
		v = 1;
		w = writable(1);
	}
</script>

{#each [1] as v}{v}{/each}
{#snippet s(v)}{v}{/snippet}
{@render s(1)}
{$w}
