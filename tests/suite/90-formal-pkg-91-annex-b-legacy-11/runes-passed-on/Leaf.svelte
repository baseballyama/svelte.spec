<svelte:options runes={true} />

<script>
	let a = $state('leaf');
</script>

<div><slot />{#each [1, 2] as x}<slot name="z">fz</slot>{/each}{a}</div>
