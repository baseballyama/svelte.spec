<script>
	import Typist from './Typist.svelte';
	let value = $state([]);
	const values = ["a","d"];
</script>

<Typist />
{#each values as v}<input type="checkbox" bind:group={value} value={v} />{/each}
<output>{JSON.stringify(value === undefined ? { undefined: true } : value)}</output>
