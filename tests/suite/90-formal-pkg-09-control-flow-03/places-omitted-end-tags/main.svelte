<table><tbody><tr><td>{#if a}b{/if}<td>{#each a as b}{b}{/each}<td>{#key a}c{/key}</table>
<ul><li>{#key a}<p>{#if b}c{/if}<div>{#await a}d{/await}</div>{/key}<li>{#if a}<li>e</li>{/if}</ul>
<svelte:boundary>{#await a}b{:then c}{#key c}d{/key}{/await}</svelte:boundary>