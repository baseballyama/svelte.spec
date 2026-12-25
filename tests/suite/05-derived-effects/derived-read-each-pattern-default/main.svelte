<script>
	let a = $state(1);
	let d = $derived(a * 2);
</script>

{#each [{}, { y: 5 }] as { y = d }}<p>{y}</p>{/each}
<button onclick={() => a++}>+</button>
