<script>
	import Typist from './Typist.svelte';
	let value = $state(1);
	const values = [2,1,"b"];
</script>

<Typist />
{#each values as v}<input type="radio" bind:group={value} value={v} />{/each}
<output>{JSON.stringify(value === undefined ? { undefined: true } : value)}</output>
