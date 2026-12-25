<script>
	import { text } from './stores.js';
	const a = text('a');
	const b = text('b');
	const c = text('c');
	const d = text('d');
	const e = text('e');
	const f = text('f');
	const g = text('g');
	const h = text('h');
	const i = text('i');
	const j = text('j');
	const k = text('k');
</script>

{#if $a}<p>{$a}</p>{:else}{/if}
{#each [$b] as x}<p>{x}</p>{/each}
{#each [] as x}{x}{:else}<p>{$c}</p>{/each}
{#key $d}<p>{$d}</p>{/key}
{#if true}{@const x = $e}<p>{x}</p>{/if}
{#if true}{const x = $f}<p>{x}</p>{/if}
{@html '<p>' + $i + '</p>'}
{#snippet s(x, y)}<p>{x}</p><p>{y}</p>{/snippet}
{@render s($g, $h)}
<svelte:element this={$j && 'p'}>{(() => $j)()}</svelte:element>
<p>{`${$k}`}</p>
