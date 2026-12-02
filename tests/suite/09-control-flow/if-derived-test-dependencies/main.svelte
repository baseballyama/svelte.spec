<script>
	let first = $state(true);
	let second = $state(false);
	let derivedSecond = $derived(second);
</script>

<button onclick={() => (first = false)}>first</button>
<button onclick={() => (second = true)}>second</button>
{#if first || derivedSecond}<p>first: {first}, second: {derivedSecond}</p>{/if}
