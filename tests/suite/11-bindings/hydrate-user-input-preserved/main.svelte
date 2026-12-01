<script>
	import Typist from './Typist.svelte';
	let value = $state('server');
	let checked = $state(false);
	let choice = $state('a');
</script>

<Typist />
<input type="text" bind:value />
<input type="checkbox" bind:checked />
<input type="radio" name="g" bind:group={choice} value="a" />
<input type="radio" name="g" bind:group={choice} value="b" />
<output>{value} {checked} {choice}</output>
