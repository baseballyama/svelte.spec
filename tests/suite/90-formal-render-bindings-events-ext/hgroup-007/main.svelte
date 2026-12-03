<script>
	import Typist from './Typist.svelte';
	let value = $state("b");
	const values = ["c","b","a",1];
</script>

<Typist />
{#each values as v}<input type="radio" bind:group={value} value={v} />{/each}
<output>{JSON.stringify(value === undefined ? { undefined: true } : value)}</output>
