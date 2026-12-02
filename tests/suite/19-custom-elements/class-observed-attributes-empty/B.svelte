<svelte:options customElement={{ props: { listed: { attribute: 'data-listed' } } }} />

<script>
	export let a;
	export let b = 1;
	export function fn() {}
</script>

<p>{a} {b} {$$props.listed}</p>
