<svelte:options customElement="ce-ci-r004" />

<script>
	export function slots() {
		return Object.keys($$slots).sort();
	}
</script>

<slot>fd</slot>
<slot name="a">fa</slot>
<slot name="b">fb</slot>
