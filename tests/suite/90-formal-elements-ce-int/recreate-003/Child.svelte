<svelte:options customElement="ce-ci-r003" />

<script>
	export function slots() {
		return Object.keys($$slots).sort();
	}
</script>

<slot>fd</slot>
<slot name="b">fb</slot>
