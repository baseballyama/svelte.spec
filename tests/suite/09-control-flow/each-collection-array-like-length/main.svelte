<script>
	const fraction = { length: 2.5, 0: 'x', 1: 'y', 2: 'z' };
	const string = { length: '0', 0: 'x' };
	const negative = { length: -1 };
	const nil = { length: null, 0: 'x' };
</script>

<p>{#each fraction as v}[{v}]{:else}E{/each}</p>
<p>{#each string as v}[{v}]{:else}E{/each}</p>
<p>{#each negative as v}[{v}]{:else}E{/each}</p>
<p>{#each nil as v}[{v}]{:else}E{/each}</p>
