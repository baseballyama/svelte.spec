<svelte:options runes={true} />

<script>
	import B from './B.svelte';
	let v0;
	let v1;
	let v2;
	let v3;
	let v4;
	let v5;
	let v6;
	let v7;
	let v8;
	let v9;
	let v10;
	let v11;
</script>

{#if true}<p bind:this={v0}></p>{/if}
{#if false}{:else if true}<B bind:this={v1} />{/if}
{#if false}{:else}<p bind:this={v2}></p>{/if}
{#each [1] as x (x)}<B bind:this={v3} />{/each}
{#each [] as x}{x}{:else}<p bind:this={v4}></p>{/each}
{#await 1}<B bind:this={v5} />{/await}
{#await 1 then x}{x}<p bind:this={v6}></p>{/await}
{#await 1}x{:catch}<B bind:this={v7} />{/await}
{#key 1}<p bind:this={v8}></p>{/key}
{#if true}<div><section><B bind:this={v9} /></section></div>{/if}
{#if true}{#snippet s()}<p bind:this={v10}></p>{/snippet}{@render s()}{/if}
{#key 1}<B><B bind:this={v11} /></B>{/key}
