<script>
	let a = $state(1);
	let d = $derived(a * 2);
</script>

{#snippet s(y = d)}<p>{y}</p>{/snippet}
{@render s()}
<button onclick={() => a++}>+</button>
