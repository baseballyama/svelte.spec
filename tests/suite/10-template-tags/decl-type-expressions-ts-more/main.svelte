<script lang="ts">
	let type: any = $state(1);
	let foo = {};
	let bar = 0;
	class Foo {}
</script>

{#if true}
	{type }
	{type || bar}
	{type % 2}
	{type .x}
	{type ?.x}
	{type ()}
	{type [1]}
	{type `tag`}
	{type !== 'all'}
	{type == 'all'}
	{type != 'all'}
	{type - 1}
	{type * 2}
	{type / 2}
	{type > 1}
	{type instanceof Foo}
	{type instanceof /* comment */ Object}
{/if}
