<script>
	let s = $state(1);
	const d = $derived(s);
	let { p } = $props();
	s = 2;
</script>

{const a = s}{const b = d}{const c = p}{a}{b}{c}{#if s}{const e = s}{e}{@const f = d}{f}{/if}
