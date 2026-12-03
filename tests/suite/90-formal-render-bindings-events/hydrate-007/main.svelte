<script>
	import Typist from './Typist.svelte';
	let value = $state("");
</script>

<Typist />
<input bind:value />
<output>{JSON.stringify(value)}</output>
