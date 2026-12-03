<script>
	import Typist from './Typist.svelte';
	let value = $state(["c",2]);
	const values = ["c",2];
</script>

<Typist />
{#each values as v}<input type="checkbox" bind:group={value} value={v} />{/each}
<output>{JSON.stringify(value === undefined ? { undefined: true } : value)}</output>
