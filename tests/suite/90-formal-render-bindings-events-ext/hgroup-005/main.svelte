<script>
	import Typist from './Typist.svelte';
	let value = $state(2);
	const values = ["b",2,"d"];
</script>

<Typist />
{#each values as v}<input type="radio" bind:group={value} value={v} />{/each}
<output>{JSON.stringify(value === undefined ? { undefined: true } : value)}</output>
