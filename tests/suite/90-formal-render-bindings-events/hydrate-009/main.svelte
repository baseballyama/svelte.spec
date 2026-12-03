<script>
	import Typist from './Typist.svelte';
	let value = $state(5);
</script>

<Typist />
<input bind:value />
<output>{JSON.stringify(value)}</output>
