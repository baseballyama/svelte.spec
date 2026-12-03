<svelte:options customElement={{ tag: 'ce-t-attr-own-name-initial', props: { value: { attribute: 'data-value', type: 'Number' } } }} />

<script lang="ts">
	let { value } = $props();
</script>

<p>{typeof value} {value}</p>
