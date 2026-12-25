<svelte:options runes={true} />

<script>
	let v = 0;
	export function set() {
		v = 1;
		v = 2;
	}
</script>

{v}{v}<p title={v}>{v}</p>
{#if v}{v}{/if}
