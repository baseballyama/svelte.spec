<script>
	import Typist from './Typist.svelte';
	let selected = $state(['a']);
</script>

<Typist />
<input type="checkbox" bind:group={selected} value="a" />
<input type="checkbox" bind:group={selected} value="b" />
<input type="checkbox" bind:group={selected} value="c" />
<output>{JSON.stringify(selected)}</output>
