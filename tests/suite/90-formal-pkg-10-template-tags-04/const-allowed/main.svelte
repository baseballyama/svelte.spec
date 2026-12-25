{#if true}{@const a = { b: 1 }}<button onclick={() => { a.b = 2; { let a = 1; a = 2; } }}>x</button><input bind:value={a.b} />{/if}
