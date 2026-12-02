<script>
	let lists = $state([[]]);
	let i = $state(0);
	let j = $state(0);
</script>

<input type="checkbox" bind:group={lists[i]} value="x" />
<input type="checkbox" bind:group={lists[j]} value="y" />
<input type="checkbox" bind:group={lists[i]} value="z" />
<output>{JSON.stringify(lists)}</output>
