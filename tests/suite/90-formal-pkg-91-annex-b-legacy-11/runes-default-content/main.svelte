<svelte:options runes={true} />

<script>
	import Child from './Child.svelte';
	let a = $state('a');
</script>

<Child>one<p slot="x">x{a}</p>{a}<b>two</b><p slot="unused">unused</p>{#if a}<u>{a}</u>{/if}</Child><button onclick={() => { a = 'b' }}>x</button>
