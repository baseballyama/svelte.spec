<script>
	import Typist from './Typist.svelte';
	let value = $state([1]);
	const values = [1,"d"];
</script>

<Typist />
{#each values as v}<input type="checkbox" bind:group={value} value={v} />{/each}
<output>{JSON.stringify(value === undefined ? { undefined: true } : value)}</output>
