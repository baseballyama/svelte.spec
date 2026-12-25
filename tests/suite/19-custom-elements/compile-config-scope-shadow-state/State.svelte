<svelte:options customElement={{ tag: 'ce-t-config-scope-shadow-state', shadow: { mode } }} />

<script module>
	let mode = $state('closed');

	export function open() {
		mode = 'open';
	}
</script>

<p>state</p>
