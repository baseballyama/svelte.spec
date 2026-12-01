<script>
	const values = [null, undefined, [], 0, false, '', 42, {}, { length: 0 }];
</script>

{#each values as value}<p>{#each value as v}[{v}]{:else}empty{/each}</p>{/each}
