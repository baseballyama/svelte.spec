<svelte:options runes={true} />

<script>
	let { at, p0: x0 } = $props();
	let x1 = $state(5);
	export function set() {
		x1 = 0;
		console.log(`${at}: x0 is ${x0}`);
		console.log(`${at}: x1 is ${x1}`);
	}
</script>

<b id={at}></b>
{#if x1}
	<i id="{at}.0.0.0"></i>
{/if}
