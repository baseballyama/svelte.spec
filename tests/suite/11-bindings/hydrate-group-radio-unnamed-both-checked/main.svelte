<script>
	import Typist from './Typist.svelte';
	let value = $state('a');
</script>

<Typist />
<input type="radio" value="a" bind:group={value} />
<input type="radio" value="b" bind:group={value} />
<button onclick={() => (value = 'b')}>b</button>
<output>{value}</output>
