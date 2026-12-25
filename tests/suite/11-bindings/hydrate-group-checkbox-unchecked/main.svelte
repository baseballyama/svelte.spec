<script>
	import Typist from './Typist.svelte';
	let one = $state.raw(['a']);
	let two = $state.raw(['b', undefined]);
</script>

<Typist />
<input type="checkbox" value="a" bind:group={one} />
<input type="checkbox" value="a" bind:group={one} />
<input type="checkbox" value="b" bind:group={two} />
<input type="checkbox" bind:group={two} />
<output>{one.length} {two.length} {two.includes(undefined)}</output>
