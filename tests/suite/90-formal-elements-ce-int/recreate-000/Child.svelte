<svelte:options customElement="ce-ci-r000" />

<script>
	export function slots() {
		return Object.keys($$slots).sort();
	}
</script>

<slot>fd</slot>
<slot name="a">fa</slot>
