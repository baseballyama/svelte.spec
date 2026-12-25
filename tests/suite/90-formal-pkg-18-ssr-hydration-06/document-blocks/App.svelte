<script>
	let s = $state('a');
	const hits = [];
	function hit(id) {
		hits.push(id);
		s += id;
	}
	export const set = (v) => (s = v);
	export const get = () => s;
	export const take = () => hits.splice(0);
</script>

<div id="d" onclick={() => hit('d')}><button id="b" onclick={() => hit('b')}>s&#32;{s}</button></div>{#if s.length > 2}<span id="i" onclick={() => hit('i')}>long</span>{/if}{#each s.length > 2 ? ['x', 'y', 'z'] : ['z', 'x'] as x (x)}<button id={'k' + x} onclick={() => hit('k' + x)}>{x}</button>{/each}{#key s}<span id="y">{s}</span>{/key}
