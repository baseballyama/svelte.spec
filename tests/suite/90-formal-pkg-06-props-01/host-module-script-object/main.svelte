<svelte:options customElement={{ shadow: 'none' }} />

<script module>
	export function f() {
		return $host();
	}
</script>
