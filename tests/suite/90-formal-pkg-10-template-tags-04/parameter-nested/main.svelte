{#snippet s(a)}{#if a}<p>{#each [1] as x}<button onclick={() => { const f = () => (a += x); }}>x</button>{/each}</p>{/if}{/snippet}
