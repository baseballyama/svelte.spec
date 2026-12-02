<svelte:options customElement={{ tag: 'ce-t-slot-no-shadow-legacy', shadow: 'none' }} />

<script>
	export let name;
</script>

<h1>Hello {name}!</h1>
<slot>fallback</slot>
<slot name="other"><i>other fallback</i></slot>
