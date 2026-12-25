<script>
	let x = $state(1), v = $state(1), w = $state(2);
	let list = $state([{ a: 1, b: [1, 2, 3] }]);
	let p = Promise.resolve(1);
</script>

{#each list as { b: [, n] }}{#if v}<button onclick={() => n++}>a</button>{/if}{/each}
