<script>
	let arr = $state([1, 2, 3, 4, 5]);
	let elements = $state([]);
</script>

<button onclick={() => (arr = [5, 1, 4, 2, 3])}>shuffle</button>
{#each arr as item, i (item)}
	<b bind:this={() => elements[i], (v) => (elements[i] = v)}>{item}</b>
{/each}
<output>{elements.map((e) => e?.textContent).join('')}</output>
