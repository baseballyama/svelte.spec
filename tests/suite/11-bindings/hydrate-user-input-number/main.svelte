<script>
	import Typist from './Typist.svelte';
	let value = $state(0);
</script>

<Typist />
<input type="number" bind:value />
<output>{value} ({typeof value})</output>
