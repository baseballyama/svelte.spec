<script>import C from "./C.svelte"; let a = [];</script>
<svelte:head>{#if a}<meta name="b" content="c">{/if}</svelte:head>
<div>{#if a}b{/if}{#each a as b}{b}{/each}{#key a}b{/key}{#await a}b{/await}</div>
<ul><li>{#if a}b{/if}<li>{#each a as b}{b}{/each}</ul>
<p>{#key a}b{/key}<p>{#await a}b{/await}<div>c</div>
<C>{#if a}{#each a as b}{#key b}{#await b}c{/await}{/key}{/each}{/if}</C>
<svelte:element this="b">{#each a as b}{#if b}c{/if}{:else}{#key a}d{/key}{/each}</svelte:element>
{#snippet s()}{#await a}{#if a}b{/if}{:then c}{#each c as d}{d}{/each}{:catch}{#key a}e{/key}{/await}{/snippet}