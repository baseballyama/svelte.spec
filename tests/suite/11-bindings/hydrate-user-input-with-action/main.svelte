<script>
	import Typist from './Typist.svelte';
	let value = $state('');
	let checked = $state(false);
	const noop = () => {};
</script>

<Typist />
<input bind:value use:noop />
<input type="checkbox" bind:checked use:noop />
<output>{value} {checked}</output>
