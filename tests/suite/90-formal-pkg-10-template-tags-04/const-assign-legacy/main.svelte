{#each [1] as x}{@const a = x}{#if a}<button onclick={() => { a = 2; }}>x</button>{/if}{/each}
