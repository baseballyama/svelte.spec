<script>
	import Typist from './Typist.svelte';
	let value = $state("x y");
</script>

<Typist />
<input bind:value />
<output>{JSON.stringify(value)}</output>
