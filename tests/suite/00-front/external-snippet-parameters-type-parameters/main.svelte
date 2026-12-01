<script lang="ts">
	const make = () => 'made';
</script>

{#snippet f<T extends () => string>(fn: T)}<p>{fn()}</p>{/snippet}
{@render f(make)}
