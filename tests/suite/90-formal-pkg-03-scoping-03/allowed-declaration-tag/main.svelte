{#if true}{let a = $state(1)}<button onclick={() => { a = 2; a++; [a] = []; }}>x</button>
<input bind:value={a} />{/if}
