<script>
	import Typist from './Typist.svelte';
	let value = $state('a');
</script>

<Typist />
<input type="radio" name="r" value="a" bind:group={value} />
<input type="radio" name="r" value="b" bind:group={value} />
<output>{String(value)}</output>
