<script lang="ts">
	let letters = ['a', 'b'];
</script>

{#each letters as letter: string, i}
	{@const name: string = '{}'}
	<span>{i}: {letter} {name}</span>
{/each}
