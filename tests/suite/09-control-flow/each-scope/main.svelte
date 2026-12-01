<script>
	let item = ['a', 'b'];
	let i = 'outer index';
	let x = 'outer x';
</script>

<p>{#each item as item, i}[{i}:{item}]{/each}</p>
<p>{i}</p>
<p>{#each [] as x}{x}{:else}{x}{/each}</p>
<p>{#each [{ id: 'k' }] as x, i (x.id + i)}{x.id}{/each}</p>
<p>{#each ['a'] as a}{#each ['b'] as b}{a}{b}{/each}{/each}</p>
