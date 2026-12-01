<script>
	import Show from './Show.svelte';
	const e = 7;
	let n = $state(1);
	const obj = { toString: () => 'OBJ' };
	const nul = null;
	const und = undefined;
</script>

<Show a="text" b c="" d={42} {e} f="x{n}y" g="{obj}" h="{nul}{und}" i='&amp;&lt;' j={nul} />
