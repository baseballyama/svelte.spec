<script>
	let n = $state(2);
</script>

<mrow></mrow>
{#if true}<mrow></mrow>{/if}
{#each { length: n } as _}<mrow></mrow>{/each}
