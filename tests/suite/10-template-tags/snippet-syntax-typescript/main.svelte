<script lang="ts">
	let items: string[] = ['a', 'b'];
</script>

{#snippet list<T extends string>(values: T[], format: (v: T) => string = (v) => v.toUpperCase())}
	<p>{values.map(format).join(',')}</p>
{/snippet}

{@render list(items)}
