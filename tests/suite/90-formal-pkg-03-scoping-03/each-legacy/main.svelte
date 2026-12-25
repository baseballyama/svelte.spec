<script>
	let xs = [{ a: 1 }];
</script>

{#each xs as a}<button onclick={() => { a = 2; a++; [a] = [1]; ({ a } = {}); for (a of []); }}>x</button>
<input bind:value={a} /><div bind:this={a}></div>{/each}
