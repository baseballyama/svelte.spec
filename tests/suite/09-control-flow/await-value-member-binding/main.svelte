<script>
	let p = $state(Promise.resolve({ name: 'a', x: 0 }));
</script>

{#await p then v}<input bind:value={v.name} /><button onclick={() => (v.x = 1)}>x</button>{/await}
