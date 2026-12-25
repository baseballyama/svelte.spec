<script lang="ts">
	let y = 1;
</script>

{#snippet s(x)}<p>{x}</p>{/snippet}

{@render s(y) as any}
{@render s(y)!}
{@render (s(y) satisfies any)}
