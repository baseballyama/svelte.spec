<script>
	import Typist from './Typist.svelte';
	let value = $state(1);
</script>

<Typist />
{#each [1, 2, 3] as number}
	<input type="radio" name="foo" value={number} bind:group={value} />
{/each}
<output>{value} {typeof value}</output>
