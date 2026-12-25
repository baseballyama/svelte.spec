<script>
	let x = $state(1), v = $state(1), w = $state(2);
	let list = $state([{ a: 1, b: [1, 2, 3] }]);
	let p = Promise.resolve(1);
</script>

{#each (x = 1, list) as item, x}{x}{:else}<button onclick={() => (x = 2)}>a</button>{/each}
<button onclick={() => x++}>b</button>
{#each list as x}{#snippet s()}<button onclick={() => x.a++}>c</button>{/snippet}{/each}
{#each list as item, x}<button onclick={(x) => { x = 1; }}>d</button>{/each}
