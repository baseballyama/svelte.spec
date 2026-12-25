<script>
	let x = 1, v = 1, w = 2;
	let list = [{ a: 1, b: [1, 2, 3] }];
	let p = Promise.resolve(1);
</script>

{#each list as { a, ...rest }}<p bind:this={rest}></p><p bind:this={rest.b[0].c}></p><p bind:this={a}></p>{/each}
