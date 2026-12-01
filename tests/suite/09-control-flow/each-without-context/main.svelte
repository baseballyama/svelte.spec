<script>
	let n = $state(2);
</script>

<button onclick={() => n++}>more</button>
<output>{#each { length: n }, i}<i>{i}</i>{/each}|{#each [1, 2]}<b>x</b>{/each}</output>
