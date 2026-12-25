<svelte:options customElement={{ tag: 'ce-f-p1902-typescript', props: { a: {}, b: {}, c: {}, d: {} } }} />

<script lang="ts">
	let { a = false as boolean, b = 1 as number, ...rest }: Record<string, unknown> = $props();
	let c: boolean = true;
	const d = <boolean>(false);
</script>

<p>{[a, b].map((v) => typeof v + ':' + v).join()}</p><q>{['c','d'].map((k) => typeof rest[k] + ':' + rest[k]).join()}</q>
