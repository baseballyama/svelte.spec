<svelte:options immutable />
<script>
	import Legacy from './Legacy.svelte';
	import Runes from './Runes.svelte';
	let x = { n: 1 };
	let y = { n: 1 };
	$: console.log('x ' + x.n);
	$: console.log('y ' + y.n);
</script>

<Legacy bind:p={x} />
<Runes bind:p={y} />
<button on:click={() => { x = { n: 7 }; y = { n: 7 }; }}>assign</button>
