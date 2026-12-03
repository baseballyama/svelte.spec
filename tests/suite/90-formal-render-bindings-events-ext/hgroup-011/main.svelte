<script>
	import Typist from './Typist.svelte';
	let value = $state("c");
	const values = ["c","d",2,1];
</script>

<Typist />
{#each values as v}<input type="radio" bind:group={value} value={v} />{/each}
<output>{JSON.stringify(value === undefined ? { undefined: true } : value)}</output>
