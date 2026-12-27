<svelte:options runes={false} />
<script>
	import Both from './Both.svelte';
	import After from './After.svelte';
	import Reset from './Reset.svelte';
	let k = 1;
	const reset = () => (k = 1);
</script>

<Both p={k} />
<After p={k} />
<Reset p={k} {reset} />
<button on:click={() => (k = 9)}>9</button>
<button on:click={() => (k = 2)}>2</button>
