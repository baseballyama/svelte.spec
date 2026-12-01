<svelte:options
	customElement={{
		tag: 'ce-t-extend-ts',
		extend: (C: typeof HTMLElement) =>
			class extends C {
				greet(): string {
					return 'hello';
				}
			}
	}}
/>

<script lang="ts">
	let { name = 'ts' }: { name?: string } = $props();
</script>

<p>{name}</p>
