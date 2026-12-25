<svelte:options customElement={{ tag: 'ce-t-extend-falsy-false', extend: enabled && ((C) => class extends C {}) }} />

<script module>
	const enabled = false;
</script>

<p>false</p>
