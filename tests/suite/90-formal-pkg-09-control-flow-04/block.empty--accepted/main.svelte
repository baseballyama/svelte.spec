<script>
	let x = $state(1), v = $state(1), w = $state(2);
	let list = $state([{ a: 1, b: [1, 2, 3] }]);
	let p = Promise.resolve(1);
</script>

{#if v}{:else if w}<!-- c -->{:else} <!-- c --> {/if}
{#each list as item}&#32;{:else}&nbsp;{/each}
{#key v} {v} {/key}
{#await p}{:then}{/await}
{#await p then} a {/await}
<div> </div>
{#if v}<p> </p>{/if}
