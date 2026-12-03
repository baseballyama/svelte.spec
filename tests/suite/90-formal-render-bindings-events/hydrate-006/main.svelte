<script>
	import Typist from './Typist.svelte';
	let value = $state(false);
</script>

<Typist />
<input type="checkbox" bind:checked={value} />
<output>{JSON.stringify(value)}</output>
