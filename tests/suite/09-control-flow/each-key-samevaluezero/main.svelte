<script>
	let items = $state([{ k: NaN, v: 'a' }, { k: 0, v: 'b' }]);
</script>

<button onclick={() => (items = [{ k: -0, v: 'B' }, { k: NaN, v: 'A' }])}>replace</button>
<output>{#each items as item (item.k)}<span>{item.v}</span>{/each}</output>
