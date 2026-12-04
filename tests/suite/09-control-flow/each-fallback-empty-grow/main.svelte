<script>
	let items = $state([]);
</script>

<button onclick={() => (items = ['a'])}>add</button>
<output>{#each items as item}<p>{item}</p>{:else}{/each}</output>
