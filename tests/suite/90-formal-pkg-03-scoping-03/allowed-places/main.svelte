<script>
	import { x } from './x.js';
	import Foo from './Foo.svelte';
	let a = $state(1);
	let o = $state({});
</script>

{a = 2}
{@html a = 2}
{#if true}{@const c = a = 2}{c}{/if}
{#if true}{let c = a = 2}{c}{/if}
{#if a = 2}x{/if}
{#if false}x{:else if a = 2}y{/if}
{#each [a = 2] as c}{c}{/each}
{#each [1] as c (c + (a = 2))}{c}{/each}
{#await a = 2 then c}{c}{/await}
{#key a = 2}x{/key}
<p title={a = 2}></p>
<p title="x {a = 2}"></p>
<p {...{ title: a = 2 }}></p>
<p {@attach () => { a = 2; }}></p>
<p class:x={a = 2}></p>
<p style:width="{a = 2}px"></p>
<p use:x={a = 2}></p>
<p transition:x={{ y: a = 2 }}></p>
{#each [1] as c (c)}<p animate:x={{ y: a = 2 }}></p>{/each}
<input bind:value={o[a = 2]} />
<input bind:value={() => 1, () => (a = 2)} />
<Foo x={a = 2} />
<svelte:element this={a = 2}></svelte:element>
<svelte:boundary>{a = 2}</svelte:boundary>
