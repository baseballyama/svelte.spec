<script>
	import C from './C.svelte';
	let o = { s: 1 }, call = 's', y = 1, z = 2;
</script>

{@debug}
{@debug o}
{@debug (o)}
{@debug o, y}
{@debug (o, y)}
{@debug (o), ((y)), z}
{@debug ((o, y))}
{@debug undefined}
