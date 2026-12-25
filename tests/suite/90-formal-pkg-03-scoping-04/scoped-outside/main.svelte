<script>
	import { writable } from 'svelte/store';
	const a = writable(1);
	function f(b = $a) {
		const g = (a) => a;
		{
			let a = 1;
			void a;
		}
		return g($a) + b + ((c) => $a + c)(1);
	}
</script>

{#each [$a] as b}{#each [1] as a}{a}{/each}{$a}{b}{:else}{$a}{/each}
{#snippet s(a)}{a}{/snippet}
{@render s($a)}{f()}
{#await $a then a}{a}{:catch b}{$a}{b}{/await}
{#if $a}{@const b = $a}{b}{/if}
